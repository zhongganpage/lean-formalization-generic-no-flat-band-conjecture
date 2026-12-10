import PeriodicAcoustic.Class20AxialHolomorphicAlgebra
import PeriodicAcoustic.Class20RiccatiInverseLinear
import PeriodicAcoustic.Class20RiccatiContraction
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The actual scalar holomorphic periodic inverse acts on the complete
supremum-norm algebra used by the Riccati contraction. -/

noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace PeriodicAcoustic.Class20

private theorem axialOnePeriod {U : Set ℂ} (hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U)
    (z : ℂ) (hz : z ∈ U) : z+1 ∈ U := by
  simpa only [Complex.ofReal_one] using hS z hz 1

abbrev axialRiccatiAlgebra (U : Set ℂ) (hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U) :=
  axialHolomorphicAlgebra U (axialOnePeriod hS)

instance axialRiccatiAlgebra_normedSpace (U : Set ℂ)
    (hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U) :
    NormedSpace ℝ (axialRiccatiAlgebra U hS) :=
  (Subalgebra.toNormedAlgebra (axialRiccatiAlgebra U hS)).toNormedSpace

private theorem axialUnitShift {U : Set ℂ} (hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U)
    (z : ℂ) (hz : z ∈ U) (t : ℝ) : z + (t : ℂ) • (1 : ℂ) ∈ U := by
  simpa only [smul_eq_mul, mul_one] using hS z hz t

private theorem axialExtension_periodic {U : Set ℂ} {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U}
    (f : axialRiccatiAlgebra U hS) (z : ℂ) (hz : z ∈ U) :
    axialDomainExtension f.val (z+1) = axialDomainExtension f.val z := by
  rw [axialDomainExtension_apply_mem _ (axialOnePeriod hS z hz),
    axialDomainExtension_apply_mem _ hz]
  exact f.property.2 ⟨z,hz⟩

private theorem axialExtension_add {U : Set ℂ} (f g : U →ᵇ ℂ) :
    axialDomainExtension (f+g) = (fun z => axialDomainExtension f z + axialDomainExtension g z) := by
  classical
  funext z
  by_cases hz : z ∈ U <;> simp [axialDomainExtension, hz]

private theorem axialExtension_smul {U : Set ℂ} (a : ℝ) (f : U →ᵇ ℂ) :
    axialDomainExtension (a • f) = (fun z => (a : ℂ) * axialDomainExtension f z) := by
  classical
  funext z
  by_cases hz : z ∈ U <;> simp [axialDomainExtension, hz, Complex.real_smul]

private def axialInverseElement {U : Set ℂ} (hU : IsOpen U)
    {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U}
    (v : axialRiccatiAlgebra U hS) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hRe : ∀ z : U, c ≤ (v.val z).re) (f : axialRiccatiAlgebra U hS) :
    axialRiccatiAlgebra U hS := by
  let v₀ := axialDomainExtension v.val
  let f₀ := axialDomainExtension f.val
  let W := linearizedRiccatiInverse h (1 : ℂ) v₀ f₀
  have hv : AnalyticOnNhd ℂ v₀ U := v.property.1.analyticOnNhd hU
  have hf : AnalyticOnNhd ℂ f₀ U := f.property.1.analyticOnNhd hU
  have hRe₀ (z : ℂ) (hz : z ∈ U) : c ≤ (v₀ z).re := by
    rw [show v₀ z = v.val ⟨z,hz⟩ from axialDomainExtension_apply_mem v.val hz]
    exact hRe ⟨z,hz⟩
  have hD : DifferentiableOn ℂ W U :=
    differentiableOn_linearizedRiccatiInverse hU 1 (axialUnitShift hS) hv hf hc hh hRe₀
  have hB (z : U) : ‖W z‖ ≤ ‖f‖/(2*c) := by
    apply norm_linearizedRiccatiInverse_le z.property (axialUnitShift hS) v.property.1.continuousOn
      hc (norm_nonneg f) hh hRe₀
    intro y hy
    rw [show f₀ y = f.val ⟨y,hy⟩ from axialDomainExtension_apply_mem f.val hy]
    exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨y,hy⟩
  let w : U →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z => W z) hD.continuousOn.domRestrict
      (‖f‖/(2*c)) hB
  refine ⟨w, ⟨hD.congr (fun z hz => ?_), fun z => ?_⟩⟩
  · rw [axialDomainExtension_apply_mem w hz]
    rfl
  · change W (z.val+1) = W z.val
    exact linearizedRiccatiInverse_add_period z.property (axialUnitShift hS)
      (axialExtension_periodic v) (axialExtension_periodic f) h

private theorem axialInverseElement_apply {U : Set ℂ} (hU : IsOpen U)
    {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U}
    (v : axialRiccatiAlgebra U hS) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hRe : ∀ z : U, c ≤ (v.val z).re) (f : axialRiccatiAlgebra U hS) (z : U) :
    (axialInverseElement hU v hc hh hRe f).val z =
      linearizedRiccatiInverse h 1 (axialDomainExtension v.val) (axialDomainExtension f.val) z := rfl

theorem exists_axialRiccatiInverseOperator {U : Set ℂ} (hU : IsOpen U)
    {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U}
    (v : axialRiccatiAlgebra U hS) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hRe : ∀ z : U, c ≤ (v.val z).re) :
    ∃ T : axialRiccatiAlgebra U hS →L[ℝ] axialRiccatiAlgebra U hS,
      ‖T‖ ≤ 1/(2*c) ∧ ∀ f z, (T f).val z =
        linearizedRiccatiInverse h 1 (axialDomainExtension v.val) (axialDomainExtension f.val) z := by
  let A := axialRiccatiAlgebra U hS
  let E := axialInverseElement hU v hc hh hRe
  have hEval := axialInverseElement_apply hU v hc hh hRe
  have hF (f : A) : ContinuousOn (axialDomainExtension f.val) U := f.property.1.continuousOn
  let Eₗ : A →ₗ[ℝ] A :=
    { toFun := E
      map_add' := by
        intro f g
        apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro z
        change (E (f+g)).val z = (E f).val z + (E g).val z
        simp only [E, hEval, show (f+g).val = f.val+g.val from rfl, axialExtension_add]
        simpa only [one_mul] using
          linearizedRiccatiInverse_linear z.property (axialUnitShift hS) (hF v) (hF f) (hF g) h 1 1
      map_smul' := by
        intro a f
        apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro z
        change (E (a • f)).val z = (a : ℂ) * (E f).val z
        simp only [E, hEval, show (a • f).val = a • f.val from rfl, axialExtension_smul]
        simpa only [zero_mul, add_zero] using
          linearizedRiccatiInverse_linear z.property (axialUnitShift hS) (hF v) (hF f) (hF f) h a 0 }
  have hK : 0 ≤ 1/(2*c) := by positivity
  have hNorm (f : A) : ‖Eₗ f‖ ≤ (1/(2*c))*‖f‖ := by
    change ‖(E f).val‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hK (norm_nonneg f))).mpr
    intro z
    simp only [E, hEval]
    have hB := norm_linearizedRiccatiInverse_le (f := axialDomainExtension f.val)
      z.property (axialUnitShift hS) (hF v) hc (norm_nonneg f) hh
      (fun y hy => by rw [axialDomainExtension_apply_mem _ hy]; exact hRe ⟨y,hy⟩)
      (fun y hy => by rw [axialDomainExtension_apply_mem _ hy];
                       exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨y,hy⟩)
    exact hB.trans_eq (by ring)
  let T := Eₗ.mkContinuous (1/(2*c)) hNorm
  refine ⟨T,T.opNorm_le_bound hK hNorm,fun f z => ?_⟩
  exact hEval f z

/-- The scalar periodic Riccati root is holomorphic on the same axial
domain as the coefficients and differs from the reference root by O(h). -/
theorem exists_scalarHolomorphicRiccatiRoot {U : Set ℂ} (hU : IsOpen U)
    {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) ∈ U}
    (v v' : axialRiccatiAlgebra U hS) {c M h : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hh : 0 < h)
    (hRe : ∀ z : U, c ≤ (v.val z).re) (hV' : ‖v'‖ ≤ M)
    (hSmall : 8*(1/(2*c))^2*M*h ≤ 1)
    (hDeriv : ∀ z : U, HasDerivAt
      (fun t : ℝ => axialDomainExtension v.val (z.val + (t : ℂ))) (v'.val z) 0) :
    ∃ r : axialRiccatiAlgebra U hS, ‖r-v‖ ≤ 2*(1/(2*c))*M*h ∧
      ∀ z : U, (r.val z)^2 - (h : ℂ) *
        deriv (fun t : ℝ => axialDomainExtension r.val (z.val + (t : ℂ))) 0 = (v.val z)^2 := by
  let A := axialRiccatiAlgebra U hS
  let _ : CompleteSpace A := completeSpace_axialHolomorphicAlgebra hU (axialOnePeriod hS)
  obtain ⟨T,hT,hEval⟩ := exists_axialRiccatiInverseOperator hU v hc hh hRe
  have hK : 0 < 1/(2*c) := by positivity
  obtain ⟨w,⟨hw,hwFix⟩,_⟩ :=
    existsUnique_riccatiCorrection T v' (1/(2*c)) M h hK hM hh hT hV' hSmall
  let F := w*w-h • v'
  have hF : T F = w := hwFix
  let r := v+w
  refine ⟨r,by simpa only [r,add_sub_cancel_left] using hw,fun z => ?_⟩
  have hW (y : U) : w.val y = linearizedRiccatiInverse h 1
      (axialDomainExtension v.val) (axialDomainExtension F.val) y := by
    rw [← hEval]
    exact congrArg (fun u : A => u.val y) hF.symm
  have hLine : (fun t : ℝ => axialDomainExtension w.val (z.val + (t : ℂ))) =
      (fun t : ℝ => linearizedRiccatiInverse h 1
        (axialDomainExtension v.val) (axialDomainExtension F.val) (z.val + (t : ℂ))) := by
    funext t
    rw [axialDomainExtension_apply_mem _ (hS z.val z.property t)]
    exact hW ⟨_,hS z.val z.property t⟩
  have hReal (y : ℂ) (hy : y ∈ U) : c ≤ (axialDomainExtension v.val y).re := by
    rw [axialDomainExtension_apply_mem _ hy]
    exact hRe ⟨y,hy⟩
  have hEq := linearizedRiccatiInverse_solves z.property (axialUnitShift hS)
    v.property.1.continuousOn F.property.1.continuousOn
    (axialExtension_periodic v) (axialExtension_periodic F) hc hh hReal 0
  simp only [smul_eq_mul,mul_one] at hEq
  rw [← hLine] at hEq
  simp only [Complex.ofReal_zero,add_zero,axialDomainExtension_apply_mem _ z.property] at hEq
  rw [← hW z] at hEq
  have hFz : F.val z = (w.val z)^2 - (h : ℂ)*v'.val z := by
    change w.val z * w.val z - h • v'.val z = _
    rw [pow_two,Complex.real_smul]
  rw [hFz] at hEq
  have hWr : DifferentiableAt ℝ (axialDomainExtension w.val) z.val :=
    (w.property.1.differentiableAt (hU.mem_nhds z.property)).restrictScalars ℝ
  have hAx : DifferentiableAt ℝ (fun t : ℝ => z.val+(t : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.const_add _
  have hWr' : DifferentiableAt ℝ (axialDomainExtension w.val)
      (z.val + ((0 : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_zero, add_zero] using hWr
  have hWd : DifferentiableAt ℝ
      (fun t : ℝ => axialDomainExtension w.val (z.val+(t : ℂ))) 0 := by
    exact DifferentiableAt.fun_comp' (f := fun t : ℝ => z.val+(t : ℂ))
      (g := axialDomainExtension w.val) 0 hWr' hAx
  have hRd :
      deriv (fun t : ℝ => axialDomainExtension v.val (z.val+(t : ℂ)) +
        axialDomainExtension w.val (z.val+(t : ℂ))) 0 =
      v'.val z + deriv (fun t : ℝ => axialDomainExtension w.val (z.val+(t : ℂ))) 0 :=
    ((hDeriv z).add hWd.hasDerivAt).deriv
  have hRline : (fun t : ℝ => axialDomainExtension r.val (z.val+(t : ℂ))) =
      (fun t : ℝ => axialDomainExtension v.val (z.val+(t : ℂ)) +
        axialDomainExtension w.val (z.val+(t : ℂ))) := by
    simp only [r, show (v+w).val = v.val+w.val from rfl, axialExtension_add]
  rw [hRline,hRd]
  change (v.val z + w.val z)^2 - (h : ℂ) *
    (v'.val z + deriv (fun t : ℝ => axialDomainExtension w.val (z.val + (t : ℂ))) 0) =
      (v.val z)^2
  linear_combination -hEq

end PeriodicAcoustic.Class20
