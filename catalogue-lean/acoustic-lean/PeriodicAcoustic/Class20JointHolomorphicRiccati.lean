import PeriodicAcoustic.Class20ParameterHolomorphicAlgebra
import PeriodicAcoustic.Class20ComplexDerivativeContinuity
import PeriodicAcoustic.Class20RiccatiInverseLinear
import PeriodicAcoustic.Class20RiccatiContraction

/-! Jointly complex differentiable periodic Riccati roots on a full
axial and transverse parameter collar. -/

noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {d : H}

private theorem parameterOnePeriod {U : Set H} (hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) • d ∈ U)
    (z : H) (hz : z ∈ U) : z+d ∈ U := by
  simpa only [Complex.ofReal_one,one_smul] using hS z hz 1

abbrev jointRiccatiAlgebra (U : Set H) (d : H) (hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) • d ∈ U) :=
  parameterHolomorphicAlgebra U d (parameterOnePeriod hS)

instance jointRiccatiAlgebra_normedSpace (U : Set H)
    (hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) • d ∈ U) :
    NormedSpace ℝ (jointRiccatiAlgebra U d hS) :=
  (Subalgebra.toNormedAlgebra (jointRiccatiAlgebra U d hS)).toNormedSpace

private theorem jointExtension_periodic {U : Set H} {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) • d ∈ U}
    (f : jointRiccatiAlgebra U d hS) (z : H) (hz : z ∈ U) :
    parameterDomainExtension f.val (z+d) = parameterDomainExtension f.val z := by
  rw [parameterDomainExtension_apply_mem _ (parameterOnePeriod hS z hz),
    parameterDomainExtension_apply_mem _ hz]
  exact f.property.2 ⟨z,hz⟩

omit [NormedSpace ℂ H] in
private theorem jointExtension_add {U : Set H} (f g : U →ᵇ ℂ) :
    parameterDomainExtension (f+g) = (fun z => parameterDomainExtension f z + parameterDomainExtension g z) := by
  classical
  funext z
  by_cases hz : z ∈ U <;> simp [parameterDomainExtension, hz]

omit [NormedSpace ℂ H] in
private theorem jointExtension_smul {U : Set H} (a : ℝ) (f : U →ᵇ ℂ) :
    parameterDomainExtension (a • f) = (fun z => (a : ℂ) * parameterDomainExtension f z) := by
  classical
  funext z
  by_cases hz : z ∈ U <;> simp [parameterDomainExtension, hz, Complex.real_smul]

variable [ProperSpace H]

private def jointInverseElement {U : Set H} (hU : IsOpen U)
    {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) • d ∈ U}
    (v : jointRiccatiAlgebra U d hS) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hRe : ∀ z : U, c ≤ (v.val z).re) (f : jointRiccatiAlgebra U d hS) :
    jointRiccatiAlgebra U d hS := by
  let v₀ := parameterDomainExtension v.val
  let f₀ := parameterDomainExtension f.val
  let W := linearizedRiccatiInverse h d v₀ f₀
  have hv : DifferentiableOn ℂ v₀ U := v.property.1
  have hf : DifferentiableOn ℂ f₀ U := f.property.1
  have hRe₀ (z : H) (hz : z ∈ U) : c ≤ (v₀ z).re := by
    rw [show v₀ z = v.val ⟨z,hz⟩ from parameterDomainExtension_apply_mem v.val hz]
    exact hRe ⟨z,hz⟩
  have hD : DifferentiableOn ℂ W U :=
    differentiableOn_linearizedRiccatiInverse_of_differentiableOn hU d hS hv hf hc hh hRe₀
  have hB (z : U) : ‖W z‖ ≤ ‖f‖/(2*c) := by
    apply norm_linearizedRiccatiInverse_le z.property hS v.property.1.continuousOn
      hc (norm_nonneg f) hh hRe₀
    intro y hy
    rw [show f₀ y = f.val ⟨y,hy⟩ from parameterDomainExtension_apply_mem f.val hy]
    exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨y,hy⟩
  let w : U →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z => W z) hD.continuousOn.domRestrict
      (‖f‖/(2*c)) hB
  refine ⟨w, ⟨hD.congr (fun z hz => ?_), fun z => ?_⟩⟩
  · rw [parameterDomainExtension_apply_mem w hz]
    rfl
  · change W (z.val+d) = W z.val
    exact linearizedRiccatiInverse_add_period z.property hS
      (jointExtension_periodic v) (jointExtension_periodic f) h

private theorem jointInverseElement_apply {U : Set H} (hU : IsOpen U)
    {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) • d ∈ U}
    (v : jointRiccatiAlgebra U d hS) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hRe : ∀ z : U, c ≤ (v.val z).re) (f : jointRiccatiAlgebra U d hS) (z : U) :
    (jointInverseElement hU v hc hh hRe f).val z =
      linearizedRiccatiInverse h d (parameterDomainExtension v.val) (parameterDomainExtension f.val) z := rfl

theorem exists_jointRiccatiInverseOperator {U : Set H} (hU : IsOpen U)
    {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) • d ∈ U}
    (v : jointRiccatiAlgebra U d hS) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hRe : ∀ z : U, c ≤ (v.val z).re) :
    ∃ T : jointRiccatiAlgebra U d hS →L[ℝ] jointRiccatiAlgebra U d hS,
      ‖T‖ ≤ 1/(2*c) ∧ ∀ f z, (T f).val z =
        linearizedRiccatiInverse h d (parameterDomainExtension v.val) (parameterDomainExtension f.val) z := by
  let A := jointRiccatiAlgebra U d hS
  let E := jointInverseElement hU v hc hh hRe
  have hEval := jointInverseElement_apply hU v hc hh hRe
  have hF (f : A) : ContinuousOn (parameterDomainExtension f.val) U := f.property.1.continuousOn
  let Eₗ : A →ₗ[ℝ] A :=
    { toFun := E
      map_add' := by
        intro f g
        apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro z
        change (E (f+g)).val z = (E f).val z + (E g).val z
        simp only [E, hEval, show (f+g).val = f.val+g.val from rfl, jointExtension_add]
        simpa only [one_mul] using
          linearizedRiccatiInverse_linear z.property hS (hF v) (hF f) (hF g) h 1 1
      map_smul' := by
        intro a f
        apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro z
        change (E (a • f)).val z = (a : ℂ) * (E f).val z
        simp only [E, hEval, show (a • f).val = a • f.val from rfl, jointExtension_smul]
        simpa only [zero_mul, add_zero] using
          linearizedRiccatiInverse_linear z.property hS (hF v) (hF f) (hF f) h a 0 }
  have hK : 0 ≤ 1/(2*c) := by positivity
  have hNorm (f : A) : ‖Eₗ f‖ ≤ (1/(2*c))*‖f‖ := by
    change ‖(E f).val‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hK (norm_nonneg f))).mpr
    intro z
    simp only [E, hEval]
    have hB := norm_linearizedRiccatiInverse_le (f := parameterDomainExtension f.val)
      z.property hS (hF v) hc (norm_nonneg f) hh
      (fun y hy => by rw [parameterDomainExtension_apply_mem _ hy]; exact hRe ⟨y,hy⟩)
      (fun y hy => by rw [parameterDomainExtension_apply_mem _ hy];
                       exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨y,hy⟩)
    exact hB.trans_eq (by ring)
  let T := Eₗ.mkContinuous (1/(2*c)) hNorm
  refine ⟨T,T.opNorm_le_bound hK hNorm,fun f z => ?_⟩
  exact hEval f z

/-- The actual periodic Riccati root is jointly complex differentiable
on the coefficient domain, with a uniform supremum-norm correction. -/
theorem exists_jointHolomorphicRiccatiRoot {U : Set H} (hU : IsOpen U)
    {hS : ∀ z ∈ U, ∀ t : ℝ, z+(t : ℂ) • d ∈ U}
    (v v' : jointRiccatiAlgebra U d hS) {c M h : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hh : 0 < h)
    (hRe : ∀ z : U, c ≤ (v.val z).re) (hV' : ‖v'‖ ≤ M)
    (hSmall : 8*(1/(2*c))^2*M*h ≤ 1)
    (hDeriv : ∀ z : U, HasDerivAt
      (fun t : ℝ => parameterDomainExtension v.val (z.val + (t : ℂ) • d)) (v'.val z) 0) :
    ∃ r : jointRiccatiAlgebra U d hS, ‖r-v‖ ≤ 2*(1/(2*c))*M*h ∧
      ∀ z : U, (r.val z)^2 - (h : ℂ) *
        deriv (fun t : ℝ => parameterDomainExtension r.val (z.val + (t : ℂ) • d)) 0 = (v.val z)^2 := by
  let A := jointRiccatiAlgebra U d hS
  let _ : CompleteSpace A := completeSpace_parameterHolomorphicAlgebra hU d (parameterOnePeriod hS)
  obtain ⟨T,hT,hEval⟩ := exists_jointRiccatiInverseOperator hU v hc hh hRe
  have hK : 0 < 1/(2*c) := by positivity
  obtain ⟨w,⟨hw,hwFix⟩,_⟩ :=
    existsUnique_riccatiCorrection T v' (1/(2*c)) M h hK hM hh hT hV' hSmall
  let F := w*w-h • v'
  have hF : T F = w := hwFix
  let r := v+w
  refine ⟨r,by simpa only [r,add_sub_cancel_left] using hw,fun z => ?_⟩
  have hW (y : U) : w.val y = linearizedRiccatiInverse h d
      (parameterDomainExtension v.val) (parameterDomainExtension F.val) y := by
    rw [← hEval]
    exact congrArg (fun u : A => u.val y) hF.symm
  have hLine : (fun t : ℝ => parameterDomainExtension w.val (z.val + (t : ℂ) • d)) =
      (fun t : ℝ => linearizedRiccatiInverse h d
        (parameterDomainExtension v.val) (parameterDomainExtension F.val) (z.val + (t : ℂ) • d)) := by
    funext t
    rw [parameterDomainExtension_apply_mem _ (hS z.val z.property t)]
    exact hW ⟨_,hS z.val z.property t⟩
  have hReal (y : H) (hy : y ∈ U) : c ≤ (parameterDomainExtension v.val y).re := by
    rw [parameterDomainExtension_apply_mem _ hy]
    exact hRe ⟨y,hy⟩
  have hEq := linearizedRiccatiInverse_solves z.property hS
    v.property.1.continuousOn F.property.1.continuousOn
    (jointExtension_periodic v) (jointExtension_periodic F) hc hh hReal 0
  rw [← hLine] at hEq
  simp only [Complex.ofReal_zero,zero_smul,add_zero,parameterDomainExtension_apply_mem _ z.property] at hEq
  rw [← hW z] at hEq
  have hFz : F.val z = (w.val z)^2 - (h : ℂ)*v'.val z := by
    change w.val z * w.val z - h • v'.val z = _
    rw [pow_two,Complex.real_smul]
  rw [hFz] at hEq
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  let _ : IsScalarTower ℝ ℂ H := ⟨fun a b u => by
    change (((a : ℂ)*b) • u : H) = (a : ℂ) • (b • u)
    exact mul_smul _ _ _⟩
  have hWr : DifferentiableAt ℝ (parameterDomainExtension w.val) z.val :=
    (w.property.1.differentiableAt (hU.mem_nhds z.property)).restrictScalars ℝ
  have hAx : DifferentiableAt ℝ (fun t : ℝ => z.val+(t : ℂ) • d) 0 :=
    (Complex.ofRealCLM.differentiableAt.smul_const d).const_add _
  have hWr' : DifferentiableAt ℝ (parameterDomainExtension w.val)
      (z.val + ((0 : ℝ) : ℂ) • d) := by
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hWr
  have hWd : DifferentiableAt ℝ
      (fun t : ℝ => parameterDomainExtension w.val (z.val+(t : ℂ) • d)) 0 := by
    exact DifferentiableAt.fun_comp' (f := fun t : ℝ => z.val+(t : ℂ) • d)
      (g := parameterDomainExtension w.val) 0 hWr' hAx
  have hRd :
      deriv (fun t : ℝ => parameterDomainExtension v.val (z.val+(t : ℂ) • d) +
        parameterDomainExtension w.val (z.val+(t : ℂ) • d)) 0 =
      v'.val z + deriv (fun t : ℝ => parameterDomainExtension w.val (z.val+(t : ℂ) • d)) 0 :=
    ((hDeriv z).add hWd.hasDerivAt).deriv
  have hRline : (fun t : ℝ => parameterDomainExtension r.val (z.val+(t : ℂ) • d)) =
      (fun t : ℝ => parameterDomainExtension v.val (z.val+(t : ℂ) • d) +
        parameterDomainExtension w.val (z.val+(t : ℂ) • d)) := by
    simp only [r, show (v+w).val = v.val+w.val from rfl, jointExtension_add]
  rw [hRline,hRd]
  change (v.val z + w.val z)^2 - (h : ℂ) *
    (v'.val z + deriv (fun t : ℝ => parameterDomainExtension w.val (z.val + (t : ℂ) • d)) 0) =
      (v.val z)^2
  linear_combination -hEq

end PeriodicAcoustic.Class20