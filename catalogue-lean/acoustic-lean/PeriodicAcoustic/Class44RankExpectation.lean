import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating the good and dangerous channel estimates of Class 44. -/

noncomputable section

open MeasureTheory Set

namespace PeriodicAcoustic.Class44

/-- Uniform control by the source rank and an improved estimate outside
the dangerous channels bound the mean squared Hilbert–Schmidt norm.
The underlying measure can be phase measure times counting measure on
the transverse labels. -/
theorem integral_shell_sq_le_of_rank_split
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : Set X) (hD : MeasurableSet D) (H R : X → ℝ) (K B : ℝ)
    (hH : AEStronglyMeasurable H μ) (hH₀ : ∀ᵐ x ∂μ, 0 ≤ H x)
    (hR : Integrable R μ) (hR₀ : ∀ᵐ x ∂μ, 0 ≤ R x)
    (hInside : ∀ᵐ x ∂μ, x ∈ D → H x ≤ B^2 * R x)
    (hOutside : ∀ᵐ x ∂μ, x ∉ D → H x ≤ K^2 * R x) :
    Integrable H μ ∧
      (∫ x, H x ∂μ) ≤ K^2 * (∫ x, R x ∂μ) + B^2 * (∫ x in D, R x ∂μ) := by
  classical
  let f : X → ℝ := fun x => K^2 * R x
  let g : X → ℝ := D.indicator (fun x => B^2 * R x)
  have hf : Integrable f μ := hR.const_mul _
  have hg : Integrable g μ := (hR.const_mul _).indicator hD
  have hbound : ∀ᵐ x ∂μ, H x ≤ (f + g) x := by
    filter_upwards [hR₀, hInside, hOutside] with x hx hi ho
    by_cases hd : x ∈ D
    · simp only [Pi.add_apply, f, g, indicator_of_mem hd]
      linarith only [hi hd, mul_nonneg (sq_nonneg K) hx]
    · simp only [Pi.add_apply, f, g, indicator_of_notMem hd, add_zero]
      exact ho hd
  have hInt : Integrable H μ := (hf.add hg).mono_nonneg hH hH₀ hbound
  refine ⟨hInt, (integral_mono_ae hInt (hf.add hg) hbound).trans_eq ?_⟩
  rw [integral_add' hf hg]
  simp only [f, g, integral_indicator hD, integral_const_mul]

end PeriodicAcoustic.Class44
