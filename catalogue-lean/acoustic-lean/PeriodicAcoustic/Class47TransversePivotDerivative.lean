import PeriodicAcoustic.Class47StationarySchurTest
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A moving transverse eigenbranch supplies the slope of the exact Schur pivot. -/

noncomputable section

open Filter Set
open scoped BigOperators InnerProduct InnerProductSpace Topology

namespace PeriodicAcoustic.Class47

open Class43
attribute [local instance] circleHaarMeasureSpace

private theorem pencilDerivative_inner_of_eigenbranch
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {P' M : H →L[ℂ] H}
    {u : ℝ → H} {u' : H} {energy : ℝ → ℝ} {speed E : ℝ}
    (hP : HasDerivAt P P' 0) (hSym : (P 0).toLinearMap.IsSymmetric)
    (hu : HasDerivAt u u' 0) (henergy : HasDerivAt energy speed 0) (hE : energy 0 = E)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), P t (u t) = (energy t-E) • M (u t)) :
    inner ℂ (u 0) (P' (u 0)) = (speed : ℂ)*inner ℂ (u 0) (M (u 0)) := by
  let B := ((ContinuousLinearMap.apply ℂ H (E := H)).flip).bilinearRestrictScalars ℝ
  have hEq : (fun t => P t (u t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => (energy t-E) • M (u t)) := heq
  have hLeft : HasDerivAt (fun t => P t (u t)) (P' (u 0)+P 0 u') 0 :=
    (B.hasFDerivAt.comp_hasDerivAt 0 hP).clm_apply hu
  have hRight := (henergy.sub_const E).smul ((M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hu)
  have hz : P 0 (u 0) = 0 := by simpa [hE] using hEq.eq_of_nhds
  have hd : P' (u 0)+P 0 u' = speed • M (u 0) := by
    have h := hLeft.unique (hEq.hasDerivAt_iff.mpr hRight)
    change P' (u 0)+P 0 u' = (energy 0-E) • M u'+speed • M (u 0) at h
    simpa only [hE,sub_self,zero_smul,zero_add] using h
  have hCross : inner ℂ (u 0) (P 0 u') = 0 := by
    have h := hSym (u 0) u'
    change inner ℂ (P 0 (u 0)) u' = inner ℂ (u 0) (P 0 u') at h
    rw [← h,hz,inner_zero_left]
  have h := congrArg (inner ℂ (u 0)) hd
  rw [inner_add_right,hCross,add_zero,RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_right] at h
  exact h

private theorem stationarySchurTransverseLine_analytic (b c e : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun t : ℝ => stationarySchurPhase b c e (0,t)) 0 := by
  have h (t : ℝ) : stationarySchurPhase b c e (0,t) =
      linkedPhase b c 0+t • linkedPhase e 0 0 := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [stationarySchurPhase,linkedPhase]
    · simp [stationarySchurPhase,linkedPhase,smul_eq_mul]
  rw [funext h]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

private theorem formPencil_sub_energy_apply
    (A : Field) (hA : BoundedField A) (E E' : ℝ) (k : Phase) (u : formGraph 0)
    (hu : formPencil A hA E' k u = 0) :
    formPencil A hA E k u =
      (E'-E) • ((formGraphValue 0)†.comp (formGraphValue 0)) u := by
  let M := (formGraphValue 0)†.comp (formGraphValue 0)
  have h (v : ℝ) : formPencil A hA v k u =
      (∑ i, ∑ j, (shiftedFormGrad k i)†.comp
        ((fieldEntryCLM A hA i j).comp (shiftedFormGrad k j))) u - (v:ℂ) • M u := by
    simp only [formPencil,sub_apply,smul_apply,M]
  have hK := sub_eq_zero.mp ((h E').symm.trans hu)
  rw [h,hK,← sub_smul]
  change ((E':ℂ)-(E:ℂ)) • M u = (E'-E) • M u
  rw [← Complex.ofReal_sub]
  rfl

set_option maxHeartbeats 1000000 in
/-- The transverse derivative of the exact distinguished Schur pivot
equals the eigenvalue speed times the mass of its central graph vector. -/
theorem hasDerivAt_stationaryCentralSchurMatrix_transversePivot_of_branch
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hGsym : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (basis : OrthonormalBasis (Option ι) ℂ
      (formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e (0,0))).ker)
    {u : ℝ → formGraph 0} {u' : formGraph 0} {energy : ℝ → ℝ} {speed : ℝ}
    (hu : HasDerivAt u u' 0) (henergy : HasDerivAt energy speed 0) (hE : energy 0 = E)
    (hCenter : u 0 = (basis none : formGraph 0))
    (hBranch : ∀ᶠ t in 𝓝 (0 : ℝ),
      formPencil (stationaryField α G c) hA (energy t) (stationarySchurPhase b c e (0,t)) (u t) = 0) :
    HasDerivAt (fun t : ℝ =>
      stationaryCentralSchurMatrix α G b c e hA E basis (0,t) none none)
      ((speed * ‖formGraphValue 0 (basis none : formGraph 0)‖^2 : ℝ) : ℂ) 0 := by
  let A := stationaryField α G c
  let k := stationarySchurPhase b c e
  let P (z : ℝ × ℝ) := formPencil A hA E (k z)
  let line (t : ℝ) := ((0:ℝ),t)
  let v : (P (0,0)).ker := basis none
  let M := (formGraphValue 0)†.comp (formGraphValue 0)
  have hP : AnalyticAt ℝ (P ∘ line) 0 :=
    (analyticAt_formPencil A hA E (k (0,0))).comp
      (f := k ∘ line) (stationarySchurTransverseLine_analytic b c e)
  have hSym := Inertia.formPencil_symmetric A hA
    (stationaryField_symmetric α G c hGsym) E (k (0,0))
  have hClosed := (formPencil_finite_ker_closed_range A hA a ha hell E (k (0,0))).2
  have hDerivative := hP.differentiableAt.hasDerivAt
  have hCompress := hasDerivAt_centralSchurCompression_inner P line rfl
    hP hSym hClosed _ hDerivative v v
  have hBranch' : ∀ᶠ t in 𝓝 (0 : ℝ), (P ∘ line) t (u t) = (energy t-E) • M (u t) :=
    hBranch.mono fun t ht => formPencil_sub_energy_apply A hA E (energy t) (k (line t)) (u t) ht
  have hInner := pencilDerivative_inner_of_eigenbranch hDerivative hSym hu henergy hE hBranch'
  have hMass : inner ℂ (v : formGraph 0) (M v) =
      ((‖formGraphValue 0 (v : formGraph 0)‖^2 : ℝ) : ℂ) := by
    rw [show M v = ((formGraphValue 0)†) (formGraphValue 0 v) from rfl,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  change u 0 = (v : formGraph 0) at hCenter
  rw [hCenter,hMass] at hInner
  rw [hInner,← Complex.ofReal_mul] at hCompress
  simpa only [stationaryCentralSchurMatrix,LinearMap.toMatrix_apply,
    basis.coe_toBasis_repr_apply,basis.repr_apply_apply,basis.coe_toBasis,
    ContinuousLinearMap.coe_coe,v,P,k,line] using hCompress

/-- A differentiable transverse eigenbranch of nonzero speed supplies the
nonvanishing pivot needed by the physical quadratic and cubic crossing test. -/
theorem frequently_not_present_of_stationaryCentralSchur_test_of_branch
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hα : Continuous α)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (basis : OrthonormalBasis (Option Unit) ℂ
      (formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e (0,0))).ker)
    (h₀ : passiveMeanGraph {0} 0 (basis none : formGraph 0) = (basis none : formGraph 0))
    {u : ℝ → formGraph 0} {u' : formGraph 0} {energy : ℝ → ℝ} {speed : ℝ}
    (hu : HasDerivAt u u' 0) (hEnergy : HasDerivAt energy speed 0) (hE : energy 0 = E)
    (hSpeed : speed ≠ 0) (hCenter : u 0 = (basis none : formGraph 0))
    (hBranch : ∀ᶠ t in 𝓝 (0 : ℝ),
      formPencil (stationaryField α G c) hA (energy t) (stationarySchurPhase b c e (0,t)) (u t) = 0)
    (J : SchurParabolicCubicJet (stationaryCentralSchurMatrix α G b c e hA E basis))
    (hTest : J.u₂ () ≠ 0 ∨ J.v₂ () () ≠ 0 ∨ J.v₃ () () ≠ 0) :
    ∃ᶠ z : ℝ × ℝ in 𝓝 (0,0), ¬ Present (stationaryField α G c) (stationarySchurPhase b c e z) E := by
  have hPivot := hasDerivAt_stationaryCentralSchurMatrix_transversePivot_of_branch
    α G b c e hGsym hA ha hell E basis hu hEnergy hE hCenter hBranch
  have hMass : formGraphValue 0 (basis none : formGraph 0) ≠ 0 := by
    intro hz
    have h := formGraph_zero_of_value_zero 0 (basis none : formGraph 0) hz
    exact basis.toBasis.ne_zero none (Subtype.ext h)
  have hNonzero := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero hSpeed (pow_ne_zero 2 (norm_ne_zero_iff.mpr hMass)))
  exact frequently_not_present_of_stationaryCentralSchur_test
    α G b c e hα hG hGsym hA ha hell E basis h₀ hPivot hNonzero J hTest

end PeriodicAcoustic.Class47
