import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Weak fibre resolvents

An embedding J takes a Hilbert form domain X into the ambient Hilbert
space H. A bounded operator B represents the shifted form on X. Its
weak eigenvalue equation is ⟪v, Bu⟫ = energy ⟪Jv, Ju⟫. If B is invertible,
the operator J B⁻¹ J† represents the shifted resolvent on H.
-/

namespace FlatBands
namespace Fibre

open scoped ComplexConjugate InnerProductSpace

variable {X H : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A uniformly positive self-adjoint operator on a complex Hilbert space
is a continuous linear equivalence. -/
noncomputable def coerciveEquiv (B : X →L[ℂ] X) (hB : IsSelfAdjoint B)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ (inner ℂ u (B u)).re) :
    X ≃L[ℂ] X := by
  have hnorm (u : X) : c * ‖u‖ ≤ ‖B u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmul : (c * ‖u‖) * ‖u‖ ≤ ‖B u‖ * ‖u‖ := by
      calc
        (c * ‖u‖) * ‖u‖ = c * ‖u‖ ^ 2 := by rw [pow_two, mul_assoc]
        _ ≤ (inner ℂ u (B u)).re := hcoer u
        _ ≤ ‖u‖ * ‖B u‖ := re_inner_le_norm (𝕜 := ℂ) u (B u)
        _ = ‖B u‖ * ‖u‖ := mul_comm _ _
    exact le_of_mul_le_mul_right hmul hu'
  let K : NNReal := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have hanti : AntilipschitzWith K B := B.antilipschitz_of_bound (fun u ↦ by
    change ‖u‖ ≤ c⁻¹ * ‖B u‖
    calc
      ‖u‖ = c⁻¹ * (c * ‖u‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖B u‖ := mul_le_mul_of_nonneg_left (hnorm u) (inv_nonneg.mpr hc.le))
  have hker : B.ker = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  have hrange : B.range = ⊤ := by
    calc
      B.range = B.range.topologicalClosure :=
        (ContinuousLinearMap.closed_range_of_antilipschitz hanti).symm
      _ = B.adjoint.kerᗮ := by simpa using (ContinuousLinearMap.orthogonal_ker B.adjoint).symm
      _ = ⊤ := by rw [hB.adjoint_eq, hker, Submodule.bot_orthogonal_eq_top]
  exact ContinuousLinearEquiv.ofBijective B hker hrange

@[simp] theorem coerciveEquiv_apply (B : X →L[ℂ] X) (hB : IsSelfAdjoint B)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ (inner ℂ u (B u)).re) (u : X) :
    coerciveEquiv B hB hc hcoer u = B u := by
  simp [coerciveEquiv]

/-- Riesz representation of a bounded sesquilinear form, conjugate linear
in its first argument. This represents the form in the convention
q(v, u) = ⟪v, B u⟫, so its dependence on the form is complex linear. -/
noncomputable abbrev formOperator (q : X →L⋆[ℂ] X →L[ℂ] ℂ) : X →L[ℂ] X :=
  (InnerProductSpace.continuousLinearMapOfBilin q).adjoint

theorem formOperator_inner (q : X →L⋆[ℂ] X →L[ℂ] ℂ) (u v : X) :
    inner ℂ u (formOperator q v) = q u v := by
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]

theorem formOperator_add (q b : X →L⋆[ℂ] X →L[ℂ] ℂ) :
    formOperator (q + b) = formOperator q + formOperator b := by
  ext v
  apply ext_inner_left ℂ
  intro u
  simp [formOperator_inner, inner_add_right]

theorem formOperator_smul (z : ℂ) (q : X →L⋆[ℂ] X →L[ℂ] ℂ) :
    formOperator (z • q) = z • formOperator q := by
  ext v
  apply ext_inner_left ℂ
  intro u
  simp [formOperator_inner, inner_smul_right]

theorem formOperator_isSelfAdjoint (q : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (hq : ∀ u v, star (q v u) = q u v) : IsSelfAdjoint (formOperator q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change inner ℂ (formOperator q u) v = inner ℂ u (formOperator q v)
  calc
    _ = star (inner ℂ v (formOperator q u)) :=
      (inner_conj_symm (𝕜 := ℂ) (formOperator q u) v).symm
    _ = _ := by rw [formOperator_inner, formOperator_inner, hq]

/-- The isomorphism obtained from a bounded coercive Hermitian form. -/
noncomputable def coerciveFormEquiv (q : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (hq : ∀ u v, star (q v u) = q u v)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ (q u u).re) : X ≃L[ℂ] X :=
  coerciveEquiv (formOperator q) (formOperator_isSelfAdjoint q hq) hc
    (fun u ↦ by simpa only [formOperator_inner] using hcoer u)

@[simp] theorem coerciveFormEquiv_toContinuousLinearMap (q : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (hq : ∀ u v, star (q v u) = q u v)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ (q u u).re) :
    (coerciveFormEquiv q hq hc hcoer).toContinuousLinearMap = formOperator q := by
  ext u
  simp [coerciveFormEquiv]

theorem isUnit_formOperator_of_coercive (q : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (hq : ∀ u v, star (q v u) = q u v)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ (q u u).re) :
    IsUnit (formOperator q) :=
  ⟨(coerciveFormEquiv q hq hc hcoer).toUnit, coerciveFormEquiv_toContinuousLinearMap q hq hc hcoer⟩

/-- The weak equation for a nonzero form-domain vector. The spectral
parameter includes the scalar shift used to make the form coercive. -/
def IsWeakEigenpair (J : X →L[ℂ] H) (B : X →L[ℂ] X) (u : X) (energy : ℂ) : Prop :=
  u ≠ 0 ∧ B u = energy • J.adjoint (J u)

theorem isWeakEigenpair_iff_forall_inner (J : X →L[ℂ] H) (B : X →L[ℂ] X) (u : X)
    (energy : ℂ) : IsWeakEigenpair J B u energy ↔
    u ≠ 0 ∧ ∀ v : X, inner ℂ v (B u) = energy * inner ℂ (J v) (J u) := by
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun v ↦ ?_⟩
    rw [h, inner_smul_right, J.adjoint_inner_right]
  · rintro ⟨hu, h⟩
    refine ⟨hu, ext_inner_left ℂ (fun v ↦ ?_)⟩
    rw [inner_smul_right, J.adjoint_inner_right]
    exact h v

theorem isWeakEigenpair_formOperator_iff (J : X →L[ℂ] H) (q : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (u : X) (energy : ℂ) :
    IsWeakEigenpair J (formOperator q) u energy ↔
    u ≠ 0 ∧ ∀ v : X, q v u = energy * inner ℂ (J v) (J u) := by
  rw [isWeakEigenpair_iff_forall_inner]
  simp only [formOperator_inner]

/-- The shifted resolvent obtained from the inverse of the form operator. -/
noncomputable def weakResolvent (J : X →L[ℂ] H) (B : X ≃L[ℂ] X) : H →L[ℂ] H :=
  J.comp (B.symm.toContinuousLinearMap.comp J.adjoint)

@[simp] theorem weakResolvent_apply (J : X →L[ℂ] H) (B : X ≃L[ℂ] X) (v : H) :
    weakResolvent J B v = J (B.symm (J.adjoint v)) := rfl

theorem weakResolvent_eq_ringInverse (J : X →L[ℂ] H) (B : X ≃L[ℂ] X) :
    weakResolvent J B = J.comp ((Ring.inverse B.toContinuousLinearMap).comp J.adjoint) := by
  change J.comp ((↑(B.toUnit⁻¹) : X →L[ℂ] X).comp J.adjoint) =
    J.comp ((Ring.inverse (↑B.toUnit : X →L[ℂ] X)).comp J.adjoint)
  rw [Ring.inverse_unit]

/-- A complex affine pencil gives a holomorphic shifted resolvent at each
point where the form operator is invertible. -/
theorem analyticAt_affineWeakResolvent (J : X →L[ℂ] H) (B₀ B₁ : X →L[ℂ] X)
    (z₀ : ℂ) (h₀ : IsUnit (B₀ + z₀ • B₁)) :
    AnalyticAt ℂ (fun z : ℂ ↦ J.comp ((Ring.inverse (B₀ + z • B₁)).comp J.adjoint)) z₀ := by
  have hAffine : AnalyticAt ℂ (fun z : ℂ ↦ B₀ + z • B₁) z₀ :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hInv : AnalyticAt ℂ Ring.inverse (B₀ + z₀ • B₁) := analyticAt_inverse h₀.unit
  have hPencil := hInv.comp (f := fun z : ℂ ↦ B₀ + z • B₁) hAffine
  let pre := (ContinuousLinearMap.compL ℂ H X X).flip J.adjoint
  let post := ContinuousLinearMap.compL ℂ H X H J
  exact ((post.comp pre).analyticAt _).comp hPencil

theorem analyticAt_affineFormResolvent (J : X →L[ℂ] H) (q b : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (z₀ : ℂ) (h₀ : IsUnit (formOperator (q + z₀ • b))) :
    AnalyticAt ℂ (fun z : ℂ ↦ J.comp ((Ring.inverse (formOperator (q + z • b))).comp J.adjoint)) z₀ := by
  simp only [formOperator_add, formOperator_smul] at h₀ ⊢
  exact analyticAt_affineWeakResolvent J (formOperator q) (formOperator b) z₀ h₀

theorem weakResolvent_isCompactOperator (J : X →L[ℂ] H) (B : X ≃L[ℂ] X)
    (hJ : IsCompactOperator J) : IsCompactOperator (weakResolvent J B) :=
  hJ.comp_clm (B.symm.toContinuousLinearMap.comp J.adjoint)

theorem weakResolvent_isSelfAdjoint (J : X →L[ℂ] H) (B : X ≃L[ℂ] X)
    (hB : IsSelfAdjoint B.toContinuousLinearMap) : IsSelfAdjoint (weakResolvent J B) := by
  have hInv : IsSelfAdjoint B.symm.toContinuousLinearMap := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change inner ℂ (B.symm u) v = inner ℂ u (B.symm v)
    simpa using (hB.isSymmetric (B.symm u) (B.symm v)).symm
  simpa [weakResolvent, ContinuousLinearMap.comp_assoc] using hInv.conj_adjoint J

/-- The weak equation is equivalent to the reciprocal eigenvalue equation
for the shifted resolvent on the embedded vector. -/
theorem weakResolvent_eigenvector_iff (J : X →L[ℂ] H) (hJ : Function.Injective J)
    (B : X ≃L[ℂ] X) (u : X) {energy : ℂ} (henergy : energy ≠ 0) :
    weakResolvent J B (J u) = energy⁻¹ • J u ↔ B u = energy • J.adjoint (J u) := by
  constructor
  · intro h
    have h₁ : B.symm (J.adjoint (J u)) = energy⁻¹ • u := by
      apply hJ
      simpa only [weakResolvent_apply, map_smul] using h
    have h₂ : J.adjoint (J u) = energy⁻¹ • B u := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply, map_smul] using congrArg B h₁
    calc
      B u = energy • (energy⁻¹ • B u) := by rw [smul_smul, mul_inv_cancel₀ henergy, one_smul]
      _ = energy • J.adjoint (J u) := congrArg (energy • ·) h₂.symm
  · intro h
    have h₁ : u = energy • B.symm (J.adjoint (J u)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply, map_smul] using congrArg B.symm h
    have h₂ : energy⁻¹ • u = B.symm (J.adjoint (J u)) := calc
      _ = energy⁻¹ • (energy • B.symm (J.adjoint (J u))) := congrArg (energy⁻¹ • ·) h₁
      _ = _ := by rw [smul_smul, inv_mul_cancel₀ henergy, one_smul]
    rw [weakResolvent_apply, ← h₂, map_smul]

/-- A nonzero spectral parameter for the fibre corresponds to a nonzero
spectral parameter for the bounded resolvent, with reciprocal value. -/
theorem exists_weakEigenpair_iff_hasEigenvalue (J : X →L[ℂ] H) (hJ : Function.Injective J)
    (B : X ≃L[ℂ] X) {energy : ℂ} (henergy : energy ≠ 0) :
    (∃ u, IsWeakEigenpair J B.toContinuousLinearMap u energy) ↔
    Module.End.HasEigenvalue (weakResolvent J B : H →ₗ[ℂ] H) (energy⁻¹) := by
  constructor
  · rintro ⟨u, hu, heq⟩
    have hJu : J u ≠ 0 := fun h ↦ hu (hJ (by simpa using h))
    have hu' := (weakResolvent_eigenvector_iff J hJ B u henergy).2 heq
    have hJu' : Module.End.HasEigenvector (weakResolvent J B : H →ₗ[ℂ] H)
        (energy⁻¹) (J u) := ⟨Module.End.mem_eigenspace_iff.mpr hu', hJu⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector hJu'
  · intro h
    obtain ⟨v, hv, hv_ne⟩ := h.exists_hasEigenvector
    have heq : weakResolvent J B v = energy⁻¹ • v := Module.End.mem_eigenspace_iff.mp hv
    let u : X := energy • B.symm (J.adjoint v)
    have hJu : J u = v := by
      rw [show u = energy • B.symm (J.adjoint v) by rfl, map_smul, ← weakResolvent_apply, heq,
        smul_smul, mul_inv_cancel₀ henergy, one_smul]
    have hu_ne : u ≠ 0 := fun h ↦ hv_ne (by simpa [h] using hJu.symm)
    refine ⟨u, hu_ne, ?_⟩
    exact (weakResolvent_eigenvector_iff J hJ B u henergy).1 (by simpa only [hJu] using heq)

theorem exists_weakEigenpair_iff_mem_spectrum (J : X →L[ℂ] H) (hJ : Function.Injective J)
    (hJcompact : IsCompactOperator J) (B : X ≃L[ℂ] X) {energy : ℂ} (henergy : energy ≠ 0) :
    (∃ u, IsWeakEigenpair J B.toContinuousLinearMap u energy) ↔
    energy⁻¹ ∈ spectrum ℂ (weakResolvent J B) :=
  (exists_weakEigenpair_iff_hasEigenvalue J hJ B henergy).trans
    ((weakResolvent_isCompactOperator J B hJcompact).hasEigenvalue_iff_mem_spectrum
      (inv_ne_zero henergy))

/-- The reciprocal-energy eigenvector graph of a norm-continuous compact
resolvent family is closed. Using I − (E + M)R avoids dividing by E + M. -/
theorem isClosed_resolventEnergyGraph {S : Type*} [TopologicalSpace S]
    (R : S → H →L[ℂ] H) (hR : Continuous R) (hRc : ∀ s, IsCompactOperator (R s))
    (M : ℝ) :
    IsClosed {p : S × ℝ | ∃ v : H, v ≠ 0 ∧ ((p.2 + M : ℝ) : ℂ) • R p.1 v = v} := by
  let K : S × ℝ → H →L[ℂ] H := fun p ↦ ((p.2 + M : ℝ) : ℂ) • R p.1
  have hK : Continuous K :=
    (Complex.continuous_ofReal.comp (continuous_snd.add continuous_const)).smul
      (hR.comp continuous_fst)
  have hClosed : IsClosed {p : S × ℝ | ¬ IsUnit (1 - K p)} :=
    (Units.isOpen.preimage (continuous_const.sub hK)).isClosed_compl
  convert hClosed using 1
  ext p
  change (∃ v : H, v ≠ 0 ∧ K p v = v) ↔ ¬ IsUnit (1 - K p)
  have hc : IsCompactOperator (K p) := (hRc p.1).smul ((p.2 + M : ℝ) : ℂ)
  have hσ : (1 : ℂ) ∈ spectrum ℂ (K p) ↔ ¬ IsUnit (1 - K p) := by
    simp [spectrum.mem_iff]
  rw [← hσ, ← hc.hasEigenvalue_iff_mem_spectrum one_ne_zero]
  constructor
  · rintro ⟨v, hv, heq⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    simpa using heq
  · intro h
    obtain ⟨v, hv, hv_ne⟩ := h.exists_hasEigenvector
    exact ⟨v, hv_ne, by simpa using Module.End.mem_eigenspace_iff.mp hv⟩

end Fibre
end FlatBands
