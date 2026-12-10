import PeriodicAcoustic.AxialProjection
import PeriodicAcoustic.ComplexPhysicalPersistence

/-! The analytic pencil restricted to one axial sector, represented on the
fixed Hilbert graph by putting the identity on the orthogonal complement. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators
open scoped InnerProductSpace

namespace PeriodicAcoustic

def projectedOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q T : H →L[ℂ] H) : H →L[ℂ] H :=
  Q.comp (T.comp Q) + (ContinuousLinearMap.id ℂ H - Q)

theorem projectedOperator_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q T : H →L[ℂ] H) (hQ : ∀ u v, inner ℂ (Q u) v = inner ℂ u (Q v))
    (hiq : ∀ u, Q (Q u) = Q u) (u : H) :
    (inner ℂ u (projectedOperator Q T u)).re =
      (inner ℂ (Q u) (T (Q u))).re + ‖u - Q u‖^2 := by
  have horth : inner ℂ (Q u) (u - Q u) = 0 := by
    rw [hQ, map_sub, hiq, sub_self, inner_zero_right]
  have hnorm : (inner ℂ (u-Q u) (u-Q u)).re = ‖u-Q u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hrem : inner ℂ u (u-Q u) = inner ℂ (u-Q u) (u-Q u) := by
    rw [inner_sub_left, horth, sub_zero]
  simp only [projectedOperator, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, inner_add_right, ← hQ u (T (Q u)), hrem, Complex.add_re, hnorm]

private theorem orthogonal_decomp_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Q : H →L[ℂ] H)
    (hQ : ∀ u v, inner ℂ (Q u) v = inner ℂ u (Q v)) (hiq : ∀ u, Q (Q u) = Q u)
    (u : H) : ‖u‖^2 = ‖Q u‖^2 + ‖u-Q u‖^2 := by
  have horth : inner ℂ (Q u) (u-Q u) = 0 := by
    rw [hQ, map_sub, hiq, sub_self, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Q u) (u-Q u) horth
  rw [show Q u + (u - Q u) = u by abel] at h
  simpa only [sq] using h

theorem projectedOperator_of_kernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q T : H →L[ℂ] H) (u : H) (hu : Q u = u) (hp : T u = 0) :
    projectedOperator Q T u = 0 := by
  simp only [projectedOperator, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, hu, hp, map_zero, sub_self, add_zero]

theorem projection_eq_self_of_projectedOperator_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Q T : H →L[ℂ] H) (u : H)
    (hi : ∀ v, Q (Q v) = Q v) (hp : projectedOperator Q T u = 0) : Q u = u := by
  have h : Q (T (Q u)) + (u - Q u) = 0 := hp
  have hc := congrArg Q h
  rw [map_add, map_sub, hi, hi, sub_self, add_zero, map_zero] at hc
  rw [hc, zero_add] at h
  exact (sub_eq_zero.mp h).symm

/-- The identity on the inactive modes makes the full-space kernel equal
to the kernel in the active sector. -/
def sectorPencil (A : Field) (hA : BoundedField A) (E : ℝ) (r : ℤ)
    (z : Fin 3 → ℂ) : formGraph 0 →L[ℂ] formGraph 0 :=
  projectedOperator (axialProjection r) (complexFormPencil A hA E z)

theorem sectorPencil_of_axial_kernel (A : Field) (hA : BoundedField A) (E : ℝ) (r : ℤ)
    (z : Fin 3 → ℂ) (u : formGraph 0) (hu : axialProjection r u = u)
    (hp : complexFormPencil A hA E z u = 0) :
    sectorPencil A hA E r z u = 0 :=
  projectedOperator_of_kernel _ _ u hu hp

theorem axial_of_sectorPencil_kernel (A : Field) (hA : BoundedField A) (E : ℝ) (r : ℤ)
    (z : Fin 3 → ℂ) (u : formGraph 0) (hp : sectorPencil A hA E r z u = 0) :
    axialProjection r u = u :=
  projection_eq_self_of_projectedOperator_kernel _ _ u (axialProjection_idempotent 0 r) hp

theorem sectorPencil_pairing (A : Field) (hA : BoundedField A) (E : ℝ) (r : ℤ)
    (z : Fin 3 → ℂ) (u : formGraph 0) :
    (inner ℂ u (sectorPencil A hA E r z u)).re =
      (inner ℂ (axialProjection r u) (complexFormPencil A hA E z (axialProjection r u))).re +
        ‖u - axialProjection r u‖^2 :=
  projectedOperator_pairing (axialProjection r) _ (axialProjection_inner 0 r)
    (axialProjection_idempotent 0 r) u

private theorem axialProjection_mem_exterior (S : Finset Index) (r : ℤ)
    (u : exteriorGraph 0 S) : axialProjection r u.1 ∈ exteriorGraph 0 S := by
  apply (mem_exteriorGraph _ _ _).mpr
  intro n hn
  change mFourierCoeff (formGraphValue 0 (axialProjection r u.1)) n = 0
  rw [axialProjection_value_coeff]
  split
  · exact (mem_exteriorGraph _ _ _).mp u.2 n hn
  · rfl

private theorem analyticAt_projectedPencil (A : Field) (hA : BoundedField A) (E : ℝ)
    (Q : formGraph 0 →L[ℂ] formGraph 0) (z : Fin 3 → ℂ) :
    AnalyticAt ℂ (fun w => projectedOperator Q (complexFormPencil A hA E w)) z := by
  unfold projectedOperator
  exact (Schur.analyticAt_comp_complex analyticAt_const
    (Schur.analyticAt_comp_complex (analyticAt_complexFormPencil A hA E z) analyticAt_const)).fun_add
    analyticAt_const

theorem projectedPencil_hasLocalHolomorphicTests (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (Q : formGraph 0 →L[ℂ] formGraph 0)
    (hQ : ∀ u v, inner ℂ (Q u) v = inner ℂ u (Q v)) (hi : ∀ u, Q (Q u) = Q u)
    (hpres : ∀ (S : Finset Index) (u : exteriorGraph 0 S), Q u.1 ∈ exteriorGraph 0 S) :
    HasLocalHolomorphicTests {z | ∃ u : formGraph 0, u ≠ 0 ∧
      projectedOperator Q (complexFormPencil A hA E z) u = 0} := by
  intro z
  let R := ∑ i, ‖z i‖
  obtain ⟨K, hK⟩ := exists_uniform_complex_exterior_cube A hA a ha hell E R
  have hR (i : Fin 3) : ‖z i‖ ≤ R :=
    Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  let S := modeCube K
  let P (w : Fin 3 → ℂ) := projectedOperator Q (complexFormPencil A hA E w)
  let D := (exteriorGraph 0 S).orthogonalProjectionOnto.comp
      ((P z).comp (exteriorGraph 0 S).subtypeL)
  let c := min (a/4) 1
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  have hco : ComplexCoercive (H := exteriorGraph 0 S) D c := by
    intro u
    let v : exteriorGraph 0 S := ⟨Q u.1, hpres S u⟩
    have h1 := hK z hR E le_rfl v
    change c * ‖u.1‖^2 ≤
      (inner ℂ u ((exteriorGraph 0 S).orthogonalProjectionOnto (P z u.1))).re
    rw [(exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
    change _ ≤ (inner ℂ u.1 (projectedOperator Q (complexFormPencil A hA E z) u.1)).re
    rw [projectedOperator_pairing Q _ hQ hi, orthogonal_decomp_norm_sq Q hQ hi, mul_add]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (min_le_left (a/4) 1) (sq_nonneg ‖v‖)).trans h1
    · exact mul_le_of_le_one_left (sq_nonneg _) (min_le_right (a/4) 1)
  exact local_holomorphic_det_of_analytic_pencil P (analyticAt_projectedPencil A hA E Q) z S
    ⟨(hco.equiv hc).toUnit, rfl⟩

theorem sectorPencil_hasLocalHolomorphicTests (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (r : ℤ) :
    HasLocalHolomorphicTests {z | ∃ u : formGraph 0, u ≠ 0 ∧ sectorPencil A hA E r z u = 0} :=
  projectedPencil_hasLocalHolomorphicTests A hA a ha hell E (axialProjection r)
    (axialProjection_inner 0 r) (axialProjection_idempotent 0 r)
    (fun S u => axialProjection_mem_exterior S r u)

end PeriodicAcoustic
