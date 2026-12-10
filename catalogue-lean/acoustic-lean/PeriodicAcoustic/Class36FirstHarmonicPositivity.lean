import PeriodicAcoustic.Class35FirstHarmonic
import PeriodicAcoustic.Class37CirclePolynomialMomentum

/-! The exact pointwise positivity condition for the first-harmonic profile. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class35

open Class43

/-- On each axial circle the profile attains its lower contrast bound. -/
theorem firstHarmonicProfile_attains_axial_lower (a : TransverseCell → ℝ)
    (β : TransverseCell → ℂ) (y : TransverseCell) :
    ∃ t : UnitAddCircle,
      firstHarmonicProfile a β (Class37.axialCirclePoint t y) = a y - 2 * ‖β y‖ := by
  suffices h : ∃ t : UnitAddCircle, (β y * fourier 1 t).re = -‖β y‖ by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    have hy : transversePoint (Class37.axialCirclePoint t y) = y := by
      funext j
      rfl
    have ht₀ : Class37.axialCirclePoint t y 0 = t := rfl
    rw [firstHarmonicProfile, hy, ht₀, ht]
    ring
  by_cases hβ : β y = 0
  · exact ⟨0, by simp [hβ]⟩
  · have hnorm : ‖β y‖ ≠ 0 := norm_ne_zero_iff.mpr hβ
    let z : ℂ := -conj (β y) / (‖β y‖ : ℂ)
    have hz : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self hnorm]
    obtain ⟨t, ht⟩ := Class37.exists_fourier_one_eq hz
    refine ⟨t, ?_⟩
    rw [ht]
    dsimp only [z]
    rw [← mul_div_assoc, mul_neg, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re,
      neg_div, pow_two, mul_div_cancel_right₀ _ hnorm]

/-- Strict positivity of the literal coefficient is equivalent to
the pointwise strict first-harmonic contrast condition. -/
theorem firstHarmonicProfile_pos_iff (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) :
    (∀ x, 0 < firstHarmonicProfile a β x) ↔ ∀ y, 2 * ‖β y‖ < a y := by
  refine ⟨?_, firstHarmonicProfile_pos a β⟩
  intro h y
  obtain ⟨t, ht⟩ := firstHarmonicProfile_attains_axial_lower a β y
  have hp := h (Class37.axialCirclePoint t y)
  rw [ht] at hp
  exact sub_pos.mp hp

end PeriodicAcoustic.Class35
