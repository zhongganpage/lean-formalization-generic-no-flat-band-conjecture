import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Group.MinMax

/-! The Class 60 axial partition and its quadratic localization defect. -/

noncomputable section

namespace PeriodicAcoustic.Class60

/-- The cutoff angle is zero up to radius `N`, linear up to radius
`2 * N` and constant at `π / 2` beyond that. -/
def axialCutoffAngle (N x : ℝ) : ℝ :=
  (Real.pi / 2) * min 1 (max 0 ((|x| - N) / N))

def axialCutoffLow (N x : ℝ) : ℝ := Real.cos (axialCutoffAngle N x)

def axialCutoffHigh (N x : ℝ) : ℝ := Real.sin (axialCutoffAngle N x)

def axialCutoffDefect (N x y : ℝ) : ℝ :=
  1 - Real.cos (axialCutoffAngle N x - axialCutoffAngle N y)

theorem axialCutoffAngle_eq_zero {N x : ℝ} (hN : 0 < N) (hx : |x| ≤ N) :
    axialCutoffAngle N x = 0 := by
  rw [axialCutoffAngle, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hN.le)]
  norm_num

theorem axialCutoffAngle_eq_pi_div_two {N x : ℝ} (hN : 0 < N) (hx : 2 * N ≤ |x|) :
    axialCutoffAngle N x = Real.pi / 2 := by
  have hle : 1 ≤ (|x| - N) / N := (le_div_iff₀ hN).mpr (by linarith)
  rw [axialCutoffAngle, min_eq_left (hle.trans (le_max_right _ _)), mul_one]

theorem axialCutoff_partition (N x : ℝ) :
    axialCutoffLow N x ^ 2 + axialCutoffHigh N x ^ 2 = 1 := by
  simpa only [axialCutoffLow, axialCutoffHigh, add_comm] using
    Real.sin_sq_add_cos_sq (axialCutoffAngle N x)

theorem axialCutoffDefect_eq_sub_products (N x y : ℝ) :
    axialCutoffDefect N x y =
      1 - (axialCutoffLow N x * axialCutoffLow N y +
        axialCutoffHigh N x * axialCutoffHigh N y) := by
  simp only [axialCutoffDefect, axialCutoffLow, axialCutoffHigh, Real.cos_sub]

theorem axialCutoffDefect_eq_zero_of_inner {N x y : ℝ} (hN : 0 < N)
    (hx : |x| ≤ N) (hy : |y| ≤ N) : axialCutoffDefect N x y = 0 := by
  simp only [axialCutoffDefect, axialCutoffAngle_eq_zero hN hx,
    axialCutoffAngle_eq_zero hN hy, sub_self, Real.cos_zero]

theorem axialCutoffDefect_eq_zero_of_outer {N x y : ℝ} (hN : 0 < N)
    (hx : 2 * N ≤ |x|) (hy : 2 * N ≤ |y|) : axialCutoffDefect N x y = 0 := by
  simp only [axialCutoffDefect, axialCutoffAngle_eq_pi_div_two hN hx,
    axialCutoffAngle_eq_pi_div_two hN hy, sub_self, Real.cos_zero]

theorem axialCutoffDefect_nonneg (N x y : ℝ) : 0 ≤ axialCutoffDefect N x y :=
  sub_nonneg.mpr (Real.cos_le_one _)

theorem axialCutoffAngle_sub_abs_le {N : ℝ} (hN : 0 < N) (x y : ℝ) :
    |axialCutoffAngle N x - axialCutoffAngle N y| ≤ Real.pi / (2 * N) * |x - y| := by
  let u := (|x| - N) / N
  let v := (|y| - N) / N
  have habs : abs (|x| - |y|) ≤ |x - y| := by
    have hx : |x| ≤ |x - y| + |y| := by
      simpa only [sub_add_cancel] using (abs_add_le (x - y) y)
    have hy : |y| ≤ |x - y| + |x| := by
      simpa only [sub_add_cancel, abs_sub_comm y x] using (abs_add_le (y - x) x)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hmax : |max 0 u - max 0 v| ≤ |u - v| := by
    rw [max_comm 0 u, max_comm 0 v]
    exact abs_max_sub_max_le_abs u v 0
  have hmin : |min 1 (max 0 u) - min 1 (max 0 v)| ≤ |max 0 u - max 0 v| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 u - max 0 v))]
      using abs_min_sub_min_le_max (1 : ℝ) (max 0 u) 1 (max 0 v)
  have huv : |u - v| ≤ |x - y| / N := by
    dsimp [u, v]
    rw [← sub_div, show |x| - N - (|y| - N) = |x| - |y| by ring, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right habs hN.le
  dsimp only [axialCutoffAngle]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  calc
    _ ≤ (Real.pi / 2) * (|x - y| / N) :=
      mul_le_mul_of_nonneg_left (hmin.trans (hmax.trans huv)) (by positivity)
    _ = _ := by ring

private theorem one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hc := Real.cos_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at hc
  have hs : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := Real.sin_sq_le_sq
  nlinarith only [hc, hs, Real.sin_sq_add_cos_sq (t / 2)]

/-- The defect is quadratic in the angular Lipschitz bound. -/
theorem axialCutoffDefect_le {N : ℝ} (hN : 0 < N) (x y : ℝ) :
    axialCutoffDefect N x y ≤ Real.pi ^ 2 * (x - y) ^ 2 / (8 * N ^ 2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (axialCutoffAngle_sub_abs_le hN x y) 2
  rw [sq_abs] at h
  calc
    _ ≤ (axialCutoffAngle N x - axialCutoffAngle N y) ^ 2 / 2 := one_sub_cos_le_half_sq _
    _ ≤ (Real.pi / (2 * N) * |x - y|) ^ 2 / 2 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by rw [mul_pow, sq_abs]; ring

end PeriodicAcoustic.Class60
