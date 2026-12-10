import PeriodicAcoustic.Class47CentralSchurSector
import PeriodicAcoustic.Class47CentralSchurPencilDerivative
import PeriodicAcoustic.Class47CrossingTaylor

/-! The exact stationary Class 47 Schur matrix on the linked real chart. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class47

open Class43

/-- Axial motion along the mixed direction and independent transverse
motion in the chosen simple-crossing direction. -/
def stationarySchurPhase (b c e : Fin 2 → ℝ) (z : ℝ × ℝ) : Phase :=
  linkedPhase (b+z.2 • e) c z.1

private theorem stationarySchurPhase_analytic (b c e : Fin 2 → ℝ) :
    AnalyticAt ℝ (stationarySchurPhase b c e) (0,0) := by
  have h (z : ℝ × ℝ) : stationarySchurPhase b c e z =
      linkedPhase b c 0+z.1 • linkedDirection c+z.2 • linkedPhase e 0 0 := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [stationarySchurPhase,linkedPhase,linkedDirection]
    · simp only [stationarySchurPhase,linkedPhase,linkedDirection,Fin.cases_succ,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul]
      ring
  rw [funext h]
  exact (analyticAt_const.add (analyticAt_fst.smul analyticAt_const)).add
    (analyticAt_snd.smul analyticAt_const)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact Schur matrix of the physical stationary pencil in the
specified orthonormal basis of its central kernel. -/
def stationaryCentralSchurMatrix
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hA : BoundedField (stationaryField α G c)) (E : ℝ)
    (basis : OrthonormalBasis (Option ι) ℂ
      (formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e (0,0))).ker)
    (z : ℝ × ℝ) : Matrix (Option ι) (Option ι) ℂ :=
  let P (x : ℝ × ℝ) := formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e x)
  LinearMap.toMatrix basis.toBasis basis.toBasis (centralSchurCompression P z).toLinearMap

/-- At the crossing the exact matrix is zero. Its entries are
analytic, and the same matrix detects the physical kernel at nearby
real phases. -/
theorem stationaryCentralSchurMatrix_localData
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hA : BoundedField (stationaryField α G c))
    (hGsym : ∀ y i j, G y i j = G y j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (basis : OrthonormalBasis (Option ι) ℂ
      (formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e (0,0))).ker) :
    let S := stationaryCentralSchurMatrix α G b c e hA E basis
    S (0,0) = 0 ∧ (∀ i j, AnalyticAt ℝ (fun z => S z i j) (0,0)) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (S z).IsHermitian ∧
        Nonempty ((formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e z)).ker
          ≃ₗ[ℂ] (S z).mulVecLin.ker) := by
  let A := stationaryField α G c
  let k := stationarySchurPhase b c e
  let P (z : ℝ × ℝ) := formPencil A hA E (k z)
  have hP : AnalyticAt ℝ P (0,0) :=
    (analyticAt_formPencil A hA E (k (0,0))).comp (f := k) (stationarySchurPhase_analytic b c e)
  have hSym (z : ℝ × ℝ) := Inertia.formPencil_symmetric A hA
    (stationaryField_symmetric α G c hGsym) E (k z)
  have hClosed := (formPencil_finite_ker_closed_range A hA a ha hell E (k (0,0))).2
  obtain ⟨S,hEq,hZero,hAnalytic,hData⟩ := exists_localSchur_on_kernel_with_formula P hP hSym hClosed basis
  have hActual : S = stationaryCentralSchurMatrix α G b c e hA E basis := funext hEq
  subst S
  exact ⟨hZero,hAnalytic,hData⟩

private theorem hasDerivAt_stationaryCentralSchurMatrix_axialPivot_zero
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hα : Continuous α)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (basis : OrthonormalBasis (Option ι) ℂ
      (formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e (0,0))).ker)
    (h₀ : passiveMeanGraph {0} 0 (basis none : formGraph 0) = (basis none : formGraph 0)) :
    HasDerivAt (fun s : ℝ => stationaryCentralSchurMatrix α G b c e hA E basis (s,0) none none) 0 0 :=
  hasDerivAt_stationary_centralSchur_axialPivot_zero α G b c e hα hG hGsym hA ha hell E basis h₀


private theorem parabolicJet_slope_eq_of_analytic
    {S : ℝ × ℝ → Matrix (Option Unit) (Option Unit) ℂ} (J : SchurParabolicCubicJet S)
    (hA : AnalyticAt ℝ (fun z => S z none none) (0,0)) (h₀ : S (0,0) none none = 0)
    (hs : HasDerivAt (fun s : ℝ => S (s,0) none none) 0 0)
    {aη : ℂ} (hη : HasDerivAt (fun η : ℝ => S (0,η) none none) aη 0) :
    J.aη = aη := by
  let a (z : ℝ × ℝ) := S z none none
  obtain ⟨T,hT₀,hTs,hTη⟩ := exists_schurBivariateTaylor₂_of_analyticAt hA
  have hD : HasFDerivAt a (fderiv ℝ a (0,0)) (0,0) := hA.differentiableAt.hasFDerivAt
  have hsLine : HasDerivAt (fun s : ℝ => (s,(0:ℝ))) (1,0) 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hηLine : HasDerivAt (fun η : ℝ => ((0:ℝ),η)) (0,1) 0 := by
    simpa only [id_eq] using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
  have hDₛ := hD.comp_hasDerivAt_of_eq 0 hsLine rfl
  have hDη := hD.comp_hasDerivAt_of_eq 0 hηLine rfl
  have hZ : T.constant = 0 := hT₀.trans h₀
  have hAₛ : T.axial = 0 := hTs.trans (hDₛ.unique hs)
  have hAη : T.transverse = aη := hTη.trans (hDη.unique hη)
  have hCoeff (θ : ℝ) : T.axial₂+(θ:ℂ)*aη = J.a₂+θ*J.aη := by
    have h := (T.parabolic_limits θ).2.2
    change Tendsto (fun s : ℝ => (a (s,θ*s^2)-T.constant-(s:ℂ)*T.axial)/(s:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (T.axial₂+(θ:ℂ)*T.transverse)) at h
    rw [hZ,hAₛ,hAη] at h
    have h' : Tendsto (parabolicSchurScaledEntry S θ none none 2) (𝓝[≠] 0)
        (𝓝 (T.axial₂+(θ:ℂ)*aη)) := by
      change Tendsto (fun s : ℝ => S (s,θ*s^2) none none / (s:ℂ)^2) _ _
      simpa only [mul_zero,sub_zero,a] using h
    exact tendsto_nhds_unique h' (J.pivot θ)
  have hZero := hCoeff 0
  have hOne := hCoeff 1
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at hZero
  simp only [Complex.ofReal_one,one_mul] at hOne
  rw [hZero] at hOne
  exact (add_left_cancel hOne).symm

set_option maxHeartbeats 1500000 in
/-- A nonzero Class 47 quadratic or cubic test gives actual omitted
real fibres near the stationary crossing. The transverse slope in the
test equals the genuine derivative of this exact Schur pivot. -/
theorem frequently_not_present_of_stationaryCentralSchur_test
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hα : Continuous α)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (basis : OrthonormalBasis (Option Unit) ℂ
      (formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e (0,0))).ker)
    (h₀ : passiveMeanGraph {0} 0 (basis none : formGraph 0) = (basis none : formGraph 0))
    {aη : ℂ}
    (hPivot : HasDerivAt (fun η : ℝ =>
      stationaryCentralSchurMatrix α G b c e hA E basis (0,η) none none) aη 0)
    (hη : aη ≠ 0)
    (J : SchurParabolicCubicJet (stationaryCentralSchurMatrix α G b c e hA E basis))
    (hTest : J.u₂ () ≠ 0 ∨ J.v₂ () () ≠ 0 ∨ J.v₃ () () ≠ 0) :
    ∃ᶠ z : ℝ × ℝ in 𝓝 (0,0), ¬ Present (stationaryField α G c) (stationarySchurPhase b c e z) E := by
  obtain ⟨hZero,hAnalytic,hData⟩ := stationaryCentralSchurMatrix_localData
    α G b c e hA hGsym ha hell E basis
  have hAxial := hasDerivAt_stationaryCentralSchurMatrix_axialPivot_zero
    α G b c e hα hG hGsym hA ha hell E basis h₀
  have hSlope := parabolicJet_slope_eq_of_analytic J (hAnalytic none none)
    (congrArg (fun M : Matrix (Option Unit) (Option Unit) ℂ => M none none) hZero) hAxial hPivot
  exact J.frequently_not_present (by rwa [hSlope]) (stationaryField α G c) hA E _
    (hData.mono fun _ h => h.1) (hData.mono fun _ h => h.2) hTest

set_option maxRecDepth 1400 in
set_option maxHeartbeats 2500000 in
/-- Persistent physical multiplicity gives the necessary factored
Taylor records for the actual stationary Schur matrix. In particular,
flatness gives this persistence when the central mean-zero sector has
one basis vector. -/
theorem exists_stationaryCentralSchur_factoredTaylor_of_persistent_rank
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hα : Continuous α)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (basis : OrthonormalBasis (Option ι) ℂ
      (formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e (0,0))).ker)
    (h₀ : passiveMeanGraph {0} 0 (basis none : formGraph 0) = (basis none : formGraph 0))
    (hRest : ∀ i : ι, passiveMeanGraph {0} 0 (basis (some i) : formGraph 0) = 0)
    {aη : ℂ}
    (hPivot : HasDerivAt (fun η : ℝ =>
      stationaryCentralSchurMatrix α G b c e hA E basis (0,η) none none) aη 0)
    (hη : aη ≠ 0)
    (hPersistent : Fintype.card ι ≤ minimumFibreMultiplicity (stationaryField α G c) hA E ∨
      Fintype.card ι = 1 ∧ Flat (stationaryField α G c) E) :
    ∃ T : SchurFactoredBivariateTaylor₂ (stationaryCentralSchurMatrix α G b c e hA E basis),
      T.pivot.transverse = aη ∧
      (∀ i, (T.column i).axial = 0) ∧ (∀ i j, (T.block i j).constant = 0) ∧
      (∀ i j, (T.block i j).axial = 0) := by
  let A := stationaryField α G c
  let k := stationarySchurPhase b c e
  let S := stationaryCentralSchurMatrix α G b c e hA E basis
  obtain ⟨hZero,hAnalytic,hData⟩ := stationaryCentralSchurMatrix_localData
    α G b c e hA hGsym ha hell E basis
  have hRank : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (S z).rank ≤ 1 := by
    rcases hPersistent with hMin | ⟨hCard,hFlat⟩
    · exact eventually_rankOne_of_schurKernelEquiv (𝓝 (0,0)) A hA E k S
        (hData.mono fun _ h => h.2) hMin
    · exact eventually_rankOne_of_flat_of_schurKernelEquiv (𝓝 (0,0)) hCard A hA ha hell E hFlat k S
        (hData.mono fun _ h => h.2)
  have hH := (hData.mono fun _ h => h.1).and hRank
  have hAxial := hasDerivAt_stationaryCentralSchurMatrix_axialPivot_zero
    α G b c e hα hG hGsym hA ha hell E basis h₀
  have hCol (i : ι) : ∀ᶠ η : ℝ in 𝓝 0, S (0,η) (some i) none = 0 :=
    Eventually.of_forall fun η =>
      stationary_centralSchur_transverseSlice_column_zero α G c b e hGsym hA E basis h₀ hRest η i
  obtain ⟨T,hSlope⟩ := exists_schurFactoredBivariateTaylor₂_of_analyticCrossing
    hAnalytic hH (congrArg (fun M : Matrix (Option ι) (Option ι) ℂ => M none none) hZero)
    hAxial hCol hPivot hη
  have hSlope' : T.pivot.transverse ≠ 0 := by rwa [hSlope]
  obtain ⟨hu,hv,hw,_⟩ := T.coefficients_of_rankOne hSlope' hH
  exact ⟨T,hSlope,hu,hv,hw⟩

end PeriodicAcoustic.Class47
