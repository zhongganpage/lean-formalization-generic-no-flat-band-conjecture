import PeriodicAcoustic.Class49

/-! Exact five-mode determinant obstruction for the raw axial sign comparison
on the distinguished Class 49 slice. -/

noncomputable section

namespace PeriodicAcoustic.Class49.SignMinor

def trial (j : ℕ) : ℚ := ([100, -53, 30, -16, 8][j]?.getD (0 : ℚ)) / 100

def coupling : ℚ := 49 / 100

def intercept : ℚ :=
  2 * (∑ j ∈ Finset.range 5, (j : ℚ) * trial j ^ 2) +
    2 * coupling * ∑ j ∈ Finset.range 5, (2 * j + 1 : ℚ) * trial j * trial (j + 1)

def slope : ℚ :=
  2 * (∑ j ∈ Finset.range 5, trial j ^ 2) +
    4 * coupling * ∑ j ∈ Finset.range 5, trial j * trial (j + 1)

theorem intercept_exact : intercept = -183268/1000000 := by decide +kernel

theorem slope_exact : slope = 1336192/1000000 := by decide +kernel

def diagonal (s : ℝ) : ℝ := (intercept : ℝ) + (slope : ℝ) * s

def crossing (s h : ℝ) : ℝ := (coupling : ℝ) * (s * (1 - s) + h ^ 2) / h

/-- The paired trial minor has negative determinant at every nonzero height.
The signs of both diagonal terms may be reversed with the same conclusion. -/
theorem minor_det_negative (s h : ℝ) (hh : h ≠ 0) :
    diagonal s * diagonal (1 - s) - crossing s h ^ 2 < 0 := by
  let p := s * (1 - s)
  let b : ℝ := (coupling : ℝ)
  let B : ℝ := (slope : ℝ)
  have hcross : crossing s h ^ 2 = 4 * b ^ 2 * p + (b * (p - h ^ 2) / h) ^ 2 := by
    unfold crossing p b
    field_simp [hh]
    ring
  have hdiag : diagonal s * diagonal (1 - s) = diagonal (1/2) ^ 2 - B ^ 2 * (s - 1/2) ^ 2 := by
    unfold diagonal B
    ring
  have hp : 4 * b ^ 2 * p = b ^ 2 - (2*b) ^ 2 * (s - 1/2) ^ 2 := by
    unfold p
    ring
  have hmid : diagonal (1/2) ^ 2 < b ^ 2 := by
    norm_num [diagonal, b, coupling, intercept_exact, slope_exact]
  have hB : 0 ≤ B ^ 2 - (2*b) ^ 2 := by
    norm_num [B, b, coupling, slope_exact]
  rw [hcross, hdiag, hp]
  nlinarith only [hmid, mul_nonneg hB (sq_nonneg (s - 1/2)), sq_nonneg (b * (p - h^2) / h)]

end PeriodicAcoustic.Class49.SignMinor
