import PeriodicAcoustic.Class50ParityAllocation

/-! The uniform first-harmonic allocation used by the Class 51 comparison. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class51

open Class50

/-- A missing zero axial row pays no charge at the opposite odd endpoint. -/
def uniformOddCharge (e : ℤ) : ℝ := if e = 0 then 0 else 5/24

/-- The retained odd diagonal with the constant 3/10 even charge per edge. -/
def uniformOddRemainder (n : ℤ) : ℝ :=
  3/5-uniformOddCharge (n-1)-uniformOddCharge (n+1)

theorem uniformEvenCharges : (3/10 : ℝ)+3/10 = 3/5 := by norm_num

theorem uniformOddRemainder_atUnit (n : ℤ) (hn : n = -1 ∨ n = 1) :
    uniformOddRemainder n = 47/120 := by
  rcases hn with rfl | rfl <;> norm_num [uniformOddRemainder, uniformOddCharge]

theorem uniformOddRemainder_of_notUnit (n : ℤ) (hn : n ≠ -1 ∧ n ≠ 1) :
    uniformOddRemainder n = 11/60 := by
  have hl : n-1 ≠ 0 := by omega
  have hr : n+1 ≠ 0 := by omega
  norm_num [uniformOddRemainder, uniformOddCharge, hl, hr]

/-- The uniform allocation leaves the Class 51 potential coefficient on
every odd row after applying its physical axial momentum. -/
theorem uniformOddRemainder_weighted (n : ℤ) (hn : n % 2 = 1) :
    (47/30 : ℝ) ≤ 4*uniformOddRemainder n*(n : ℝ)^2 := by
  by_cases hUnit : n = -1 ∨ n = 1
  · rw [uniformOddRemainder_atUnit n hUnit]
    rcases hUnit with rfl | rfl <;> norm_num
  have hSq : (9 : ℝ) ≤ (n : ℝ)^2 := by
    rcases (show n ≤ -3 ∨ 3 ≤ n by omega) with h | h
    · have hR : (n : ℝ) ≤ -3 := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0 ≤ -(n : ℝ)-3 by linarith)
        (show 0 ≤ -(n : ℝ)+3 by linarith)]
    · have hR : (3 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)-3 by linarith)
        (show 0 ≤ (n : ℝ)+3 by linarith)]
  rw [uniformOddRemainder_of_notUnit n (by omega)]
  linarith only [hSq]

/-- The exact Young charge for every nonzero even endpoint. -/
theorem uniformFirstHarmonic_edge_le (e : ℤ) (he : e ≠ 0) {h : ℝ} (hh : 0 ≤ h)
    {a : ℂ} (ha : ‖a‖ ≤ h/4) (u v : ℂ) :
    2*|(conj u*(a*v)).re| ≤ h*((3/10)*‖u‖^2+uniformOddCharge e*‖v‖^2) := by
  have hy := firstHarmonic_edge_le 6 1 (by norm_num) hh ha u v
  norm_num [firstHarmonicEvenAllocation, firstHarmonicOddCharge, uniformOddCharge, he] at hy ⊢
  exact hy

end PeriodicAcoustic.Class51
