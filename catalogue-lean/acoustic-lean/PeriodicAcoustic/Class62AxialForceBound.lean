import PeriodicAcoustic.Class62SharpenedRounding

/-! The exact Class 62 force grid bounds the physical axial Fourier sums,
grouped by axial and vertical displacement. -/

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59

theorem axialHopLabel_vertical_le (a : AxialHop) : (axialHopLabel a 2).natAbs ≤ 1 := by
  fin_cases a <;> decide +kernel

theorem axialVerticalCoefficientMilli_eq_sum (lag q : ℤ) :
    (axialVerticalCoefficientMilli lag q : ℚ)/1000 =
      ∑ a : AxialHop, if axialHopLabel a 0 = lag ∧ axialHopLabel a 2 = q
        then axialHopWeightQ a else 0 := by
  by_cases hlag : lag.natAbs ≤ 2
  · by_cases hq : q.natAbs ≤ 1
    · have hl : lag = -2 ∨ lag = -1 ∨ lag = 0 ∨ lag = 1 ∨ lag = 2 := by omega
      have hv : q = -1 ∨ q = 0 ∨ q = 1 := by omega
      rcases hl with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl <;> decide +kernel
    · rw [show axialVerticalCoefficientMilli lag q = 0 by
        simp [axialVerticalCoefficientMilli, show q ≠ 0 by omega,
          show q ≠ 1 by omega, show q ≠ -1 by omega]]
      simp only [Nat.cast_zero, zero_div]
      symm
      apply Finset.sum_eq_zero
      intro a _
      apply ite_eq_right
      exact fun h => hq (h.2 ▸ axialHopLabel_vertical_le a)
  · have hl : lag ≠ 0 ∧ lag ≠ 1 ∧ lag ≠ -1 ∧ lag ≠ 2 ∧ lag ≠ -2 := by omega
    simp only [axialVerticalCoefficientMilli, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1,
      hl.2.2.2.2, false_and, or_self, ite_false, Nat.cast_zero, zero_div]
    symm
    apply Finset.sum_eq_zero
    intro a _
    apply ite_eq_right
    exact fun h => hlag (h.1 ▸ axialHopLabel_axial_le a)

theorem axialVerticalCoefficientMilli_eq_sum_norm (lag q : ℤ) :
    (axialVerticalCoefficientMilli lag q : ℝ)/1000 =
      ∑ a : AxialHop, if axialHopLabel a 0 = lag ∧ axialHopLabel a 2 = q then
        ‖Class49.tensor.coefficient (axialHopLabel a) 0 0‖ else 0 := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (axialVerticalCoefficientMilli_eq_sum lag q)
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_sum, apply_ite,
    Rat.cast_zero, axialHopWeightQ_eq_norm] at h
  exact h

theorem norm_sharpenedAxialMomentum (n : ℤ) :
    ‖GaussianRat.toComplex (sharpenedAxialMomentum n)‖ =
      Real.sqrt (((n : ℝ)+1/2)^2+49/100) := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
  rw [Complex.sq_norm, Complex.normSq_apply, GaussianRat.toComplex_eq]
  simp only [sharpenedAxialMomentum, Rat.cast_add, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_ofNat, Rat.cast_one]
  ring

/-- The upward-rounded millionths force majorizes the norm of the full
horizontal Laurent sum of the actual axial tensor by the triangle inequality. -/
theorem forceEntryMillion_axialLaurent_bound (n m q : ℤ) (phase : ℤ → ℂ)
    (hphase : ∀ h, ‖phase h‖ = 1) :
    ‖∑ a : AxialHop, if axialHopLabel a 0 = n-m ∧ axialHopLabel a 2 = q then
        GaussianRat.toComplex (sharpenedAxialMomentum n * sharpenedAxialMomentum m) *
          Class49.tensor.coefficient (axialHopLabel a) 0 0 * phase (axialHopLabel a 1)
        else 0‖ ≤ (forceEntryMillion n m q : ℝ)/1000000 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [apply_ite norm, norm_zero, norm_mul, hphase, mul_one, map_mul]
  simp only [norm_sharpenedAxialMomentum]
  conv_lhs =>
    enter [2, a]
    rw [← mul_zero (Real.sqrt (((n : ℝ)+1/2)^2+49/100) *
      Real.sqrt (((m : ℝ)+1/2)^2+49/100)), ← mul_ite]
  rw [← Finset.mul_sum, ← axialVerticalCoefficientMilli_eq_sum_norm, ← Real.sqrt_mul (by positivity)]
  rw [mul_comm]
  exact forceEntryMillion_dominates n m q

end PeriodicAcoustic.Class62
