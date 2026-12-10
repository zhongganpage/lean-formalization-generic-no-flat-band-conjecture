import PeriodicAcoustic.ComplexPhysicalPersistence

/-! A bounded phase-independent operator on the physical value space
preserves the local holomorphic determinant tests for the Bloch pencil. -/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def graphPotential (W : CellL2 →L[ℂ] CellL2) : formGraph 0 →L[ℂ] formGraph 0 :=
  (formGraphValue 0).adjoint.comp (W.comp (formGraphValue 0))

/-- The potential acts on values, while the pencil is represented in the
fixed graph inner product. -/
def complexPencilWithPotential (A : Field) (hA : BoundedField A) (E : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (z : Fin 3 → ℂ) : formGraph 0 →L[ℂ] formGraph 0 :=
  complexFormPencil A hA E z + graphPotential W

theorem inner_complexPencilWithPotential (A : Field) (hA : BoundedField A) (E : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (z : Fin 3 → ℂ) (v u : formGraph 0) :
    inner ℂ v (complexPencilWithPotential A hA E W z u) =
      inner ℂ v (complexFormPencil A hA E z u) +
      inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u)) := by
  simp only [complexPencilWithPotential, add_apply, inner_add_right,
    graphPotential, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem analyticAt_complexPencilWithPotential (A : Field) (hA : BoundedField A) (E : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (z : Fin 3 → ℂ) :
    AnalyticAt ℂ (complexPencilWithPotential A hA E W) z :=
  (analyticAt_complexFormPencil A hA E z).fun_add analyticAt_const

private theorem neg_norm_bound_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : H →L[ℂ] H) (v : H) :
    -(‖W‖ * ‖v‖^2) ≤ (inner ℂ v (W v)).re := by
  have hnorm := (norm_inner_le_norm (𝕜 := ℂ) v (W v)).trans
    (mul_le_mul_of_nonneg_left (W.le_opNorm v) (norm_nonneg v))
  have habs := (Complex.abs_re_le_norm (inner ℂ v (W v))).trans hnorm
  have h := (abs_le.mp habs).1
  linarith [show ‖v‖ * (‖W‖ * ‖v‖) = ‖W‖ * ‖v‖^2 by ring]

/-- The entire perturbation is absorbed by raising the comparison energy
by the L² operator norm of the potential. No symmetry of W is needed. -/
theorem realForm_le_withPotential (A : Field) (hA : BoundedField A) (E : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (z : Fin 3 → ℂ) (u : formGraph 0) :
    (inner ℂ u (complexFormPencil A hA (E + ‖W‖) z u)).re ≤
      (inner ℂ u (complexPencilWithPotential A hA E W z u)).re := by
  let f := formGraphValue 0 u
  have hinner : (inner ℂ f f).re = ‖f‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  have h := neg_norm_bound_re W f
  rw [inner_complexPencilWithPotential, Complex.add_re]
  simp only [inner_complexFormPencil, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change _ - (E + ‖W‖)*(inner ℂ f f).re ≤ _ - E*(inner ℂ f f).re + (inner ℂ f (W f)).re
  rw [hinner]
  linarith

theorem exists_uniform_isUnit_potential_compression (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2) (B R : ℝ) :
    ∃ K : ℕ, ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ R) → ∀ E ≤ B,
      IsUnit ((exteriorGraph 0 (modeCube K)).orthogonalProjectionOnto.comp
        ((complexPencilWithPotential A hA E W z).comp (exteriorGraph 0 (modeCube K)).subtypeL)) := by
  obtain ⟨K, hK⟩ := exists_uniform_complex_exterior_cube A hA a ha hell (B+‖W‖) R
  refine ⟨K, fun z hz E hE => ?_⟩
  let S := modeCube K
  let D := (exteriorGraph 0 S).orthogonalProjectionOnto.comp
    ((complexPencilWithPotential A hA E W z).comp (exteriorGraph 0 S).subtypeL)
  have hD : ComplexCoercive (H := exteriorGraph 0 S) D (a/4) := by
    intro u
    change _ ≤ (inner ℂ u ((exteriorGraph 0 S).orthogonalProjectionOnto _)).re
    rw [(exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact (hK z hz (E+‖W‖) (by linarith) u).trans
      (realForm_le_withPotential A hA E W z u.1)
  exact ⟨(hD.equiv (by positivity)).toUnit, rfl⟩

theorem potential_kernel_locus_hasLocalHolomorphicTests (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (W : CellL2 →L[ℂ] CellL2) :
    HasLocalHolomorphicTests {z : Fin 3 → ℂ | ∃ u : formGraph 0,
      u ≠ 0 ∧ complexPencilWithPotential A hA E W z u = 0} := by
  intro z
  let R := ∑ i, ‖z i‖
  obtain ⟨K, hK⟩ := exists_uniform_isUnit_potential_compression A hA a ha hell W E R
  have hz (i) : ‖z i‖ ≤ R := Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  exact local_holomorphic_det_of_analytic_pencil _ (analyticAt_complexPencilWithPotential A hA E W)
    z (modeCube K) (hK z hz E le_rfl)

/-- An injective fibre at a single complex phase excludes persistence of
nonzero kernels at every real phase for a bounded potential operator. -/
theorem not_all_real_kernels_of_complex_witness (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (z : Fin 3 → ℂ) (hz : Function.Injective (complexPencilWithPotential A hA E W z)) :
    ¬ ∀ k : Phase, ∃ u : formGraph 0, u ≠ 0 ∧
      complexPencilWithPotential A hA E W (fun j => (k j : ℂ)) u = 0 := by
  intro hreal
  let P := {y : Fin 3 → ℂ | ∃ u : formGraph 0, u ≠ 0 ∧ complexPencilWithPotential A hA E W y u = 0}
  have hP : P = Set.univ := complex_phase_locus_eq_univ
    (potential_kernel_locus_hasLocalHolomorphicTests A hA a ha hell E W) hreal
  obtain ⟨u, hu, hker⟩ := (show z ∈ P by rw [hP]; trivial)
  exact hu (hz (hker.trans (map_zero _).symm))

end PeriodicAcoustic
