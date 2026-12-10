import PeriodicAcoustic.AxialProjection
import PeriodicAcoustic.ComplexFourierRows

/-! Invariance of first-coordinate Fourier slices for the full complex
pencil. The hypothesis uses the total Fourier coefficient, so cancellation
of redundant stored frequencies is allowed. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- All actual material coefficients that change the first frequency vanish. -/
def TrigTensor.AxialFourierSupport (A : TrigTensor) : Prop :=
  ∀ h : Index, h 0 ≠ 0 → ∀ i j, A.coefficient h i j = 0

/-- It suffices to check the frequencies in the finite input representation. -/
theorem TrigTensor.axialFourierSupport_of_frequencies (A : TrigTensor)
    (hA : ∀ g ∈ A.frequencies, g 0 = 0) : A.AxialFourierSupport := by
  intro h h0 i j
  apply A.coefficient_eq_zero_of_outside
  · intro he
    exact h0 (by rw [he]; rfl)
  · exact fun hm => h0 (hA h hm)
  · intro hm
    have hv := hA (-h) hm
    exact h0 (neg_eq_zero.mp hv)

theorem TrigTensor.complexBlochEntry_eq_zero_of_axial (A : TrigTensor) (hA : A.AxialFourierSupport)
    (z : Fin 3 → ℂ) {n m : Index} (h : n 0 ≠ m 0) : A.complexBlochEntry z n m = 0 := by
  have hnm : (n - m) 0 ≠ 0 := sub_ne_zero.mpr h
  simp [TrigTensor.complexBlochEntry, hA (n - m) hnm]

private theorem mode_test_projection (r : ℤ) (n : Index) (u : formGraph 0) :
    inner ℂ (fourierGraphMode n) (axialProjection r u) =
      if n 0 = r then inner ℂ (fourierGraphMode n) u else 0 := by
  simp only [inner_fourierGraphMode, axialProjection_value_coeff]
  split_ifs <;> simp

/-- The physical graph projection commutes with the whole complex pencil,
at every phase and energy, whenever no actual coefficient links two slices. -/
theorem TrigTensor.complexFormPencil_axialProjection (A : TrigTensor) (hA : A.AxialFourierSupport)
    (E : ℝ) (z : Fin 3 → ℂ) (r : ℤ) (u : formGraph 0) :
    complexFormPencil A.field A.boundedField E z (axialProjection r u) =
      axialProjection r (complexFormPencil A.field A.boundedField E z u) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_fourierGraphMode_tests
  intro n
  rw [inner_sub_right, mode_test_projection]
  simp only [A.inner_complexFormPencil_fourierRow, axialProjection_value_coeff]
  have hterm (m : Index) :
      A.complexBlochEntry z n m *
          (if m 0 = r then mFourierCoeff (formGraphValue 0 u) m else 0) =
        if n 0 = r then A.complexBlochEntry z n m * mFourierCoeff (formGraphValue 0 u) m else 0 := by
    by_cases h : n 0 = m 0
    · rw [h]
      split_ifs <;> simp
    · simp [A.complexBlochEntry_eq_zero_of_axial hA z h]
  simp_rw [hterm]
  by_cases h : n 0 = r <;> simp [h]

/-- Every nontrivial complex kernel contains a nonzero vector in a single
first-coordinate Fourier slice. Its index may depend on the kernel vector. -/
theorem TrigTensor.exists_axial_kernel (A : TrigTensor) (hA : A.AxialFourierSupport)
    (E : ℝ) (z : Fin 3 → ℂ) (u : formGraph 0) (hu : u ≠ 0)
    (hk : complexFormPencil A.field A.boundedField E z u = 0) :
    ∃ (r : ℤ) (v : formGraph 0), v ≠ 0 ∧ axialProjection r v = v ∧
      complexFormPencil A.field A.boundedField E z v = 0 := by
  obtain ⟨r, hr⟩ := exists_axialProjection_value_ne_zero 0 u hu
  refine ⟨r, axialProjection r u, fun hz => hr (by rw [hz, map_zero]),
    axialProjection_idempotent 0 r u, ?_⟩
  rw [A.complexFormPencil_axialProjection hA, hk, map_zero]

end PeriodicAcoustic
