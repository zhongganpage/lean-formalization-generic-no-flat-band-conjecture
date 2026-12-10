import PeriodicAcoustic.Class36FirstMomentOuterGap

/-! A sufficient smallness threshold in the original single
first-moment allowance. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class37

/-- The two signed exterior losses together cost a constant times the
same first moment, uniform in energy and transverse phase. -/
theorem axialFirstHarmonicPerturbationBudget_le (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hMoment : Summable (fun j : ℤ => (1+|(j : ℝ)|)*e j)) {τ : ℝ} (hτ : 0 ≤ τ) :
    axialFirstHarmonicPerturbationBudget τ e ≤
      (2*τ+Real.pi+1/(4*Real.pi))*(∑' j : ℤ, (1+|(j : ℝ)|)*e j) := by
  let w (j : ℤ) := (1+|(j : ℝ)|)*e j
  let K := Real.pi+1/(4*Real.pi)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hw (j : ℤ) : 0 ≤ w j := mul_nonneg (by positivity) (he j)
  have hOne (j : ℤ) : |(j : ℝ)| * e j ≤ w j :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (he j)
  have hFirst : Summable (fun j : ℤ => |(j : ℝ)| * e j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (he j)) hOne hMoment
  have hSame (j : ℤ) : (2+|(j : ℝ)|)*e j ≤ 2*w j := by
    have hj : 2+|(j : ℝ)| ≤ 2*(1+|(j : ℝ)|) := by linarith only [abs_nonneg (j : ℝ)]
    exact (mul_le_mul_of_nonneg_right hj (he j)).trans_eq (by dsimp only [w]; ring)
  have hsa : Summable (fun j : ℤ => (2+|(j : ℝ)|)*e j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (he j)) hSame (hMoment.mul_left 2)
  have hSa : axialAnticommutatorFirstMoment e ≤ 2*(∑' j, w j) := by
    rw [axialAnticommutatorFirstMoment,← tsum_mul_left]
    exact hsa.tsum_le_tsum hSame (hMoment.mul_left 2)
  have hCross (j : ℤ) : axialOuterCrossEnvelope 0 e j ≤ K*w j := by
    unfold axialOuterCrossEnvelope
    split_ifs
    · change K*|(j : ℝ)| * e j ≤ K*w j
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hOne j) hK
    · exact mul_nonneg hK (hw j)
  have hCr : (∑' j, axialOuterCrossEnvelope 0 e j) ≤ K*(∑' j, w j) := by
    rw [← tsum_mul_left]
    exact (summable_axialOuterCrossEnvelope e he hFirst 0).tsum_le_tsum hCross (hMoment.mul_left K)
  unfold axialFirstHarmonicPerturbationBudget
  calc
    _ ≤ τ*(2*(∑' j, w j))+K*(∑' j, w j) := add_le_add (mul_le_mul_of_nonneg_left hSa hτ) hCr
    _ = _ := by dsimp only [K]; ring

end PeriodicAcoustic.Class37
