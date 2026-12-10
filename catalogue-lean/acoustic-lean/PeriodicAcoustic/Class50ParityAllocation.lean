import PeriodicAcoustic.Class49LowWindow

/-! Exact Young weights for the first-harmonic edges of the Class 49 tensor.
The absent zero label removes one charge on each of the two nearest odd rows. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class50

/-- The budget charged to the even endpoint of a first-harmonic edge. -/
def firstHarmonicEvenAllocation (e o : ℤ) : ℝ :=
  if e = 2 ∨ e = -2 then
    if o = 1 ∨ o = -1 then 11 / 25 else 4 / 25
  else if e = 4 ∨ e = -4 then
    if o = 3 ∨ o = -3 then 43 / 100 else 17 / 100
  else 3 / 10

/-- The dual Young budget at the odd endpoint. A missing even zero mode
incurs no charge. -/
def firstHarmonicOddCharge (e o : ℤ) : ℝ :=
  if e = 0 then 0 else 1 / (16 * firstHarmonicEvenAllocation e o)

/-- The part of the diagonal coefficient available on an odd row after
its two first-harmonic edges have been charged. -/
def firstHarmonicOddRemainder (o : ℤ) : ℝ :=
  3 / 5 - firstHarmonicOddCharge (o - 1) o - firstHarmonicOddCharge (o + 1) o

theorem firstHarmonicEvenAllocation_pos (e o : ℤ) :
    0 < firstHarmonicEvenAllocation e o := by
  unfold firstHarmonicEvenAllocation
  split <;> (try split) <;> (try split) <;> norm_num

/-- The two incident edges spend precisely the available budget at every
nonzero even row. -/
theorem firstHarmonicEvenAllocation_sum (e : ℤ) :
    firstHarmonicEvenAllocation e (e - 1) + firstHarmonicEvenAllocation e (e + 1) =
      3 / 5 := by
  by_cases h₂ : e = 2 ∨ e = -2
  · rcases h₂ with rfl | rfl <;> norm_num [firstHarmonicEvenAllocation]
  by_cases h₄ : e = 4 ∨ e = -4
  · rcases h₄ with rfl | rfl <;> norm_num [firstHarmonicEvenAllocation]
  norm_num [firstHarmonicEvenAllocation, h₂, h₄]

theorem firstHarmonicOddRemainder_one :
    firstHarmonicOddRemainder 1 = 403 / 880 := by
  norm_num [firstHarmonicOddRemainder, firstHarmonicOddCharge, firstHarmonicEvenAllocation]

theorem firstHarmonicOddRemainder_three :
    firstHarmonicOddRemainder 3 * (3 : ℝ) ^ 2 = 7929 / 13760 := by
  norm_num [firstHarmonicOddRemainder, firstHarmonicOddCharge, firstHarmonicEvenAllocation]

theorem firstHarmonicOddRemainder_five :
    firstHarmonicOddRemainder 5 * (5 : ℝ) ^ 2 = 245 / 408 := by
  norm_num [firstHarmonicOddRemainder, firstHarmonicOddCharge, firstHarmonicEvenAllocation]

/-- Once the physical axial momentum is included, every odd row leaves
at least the budget attained at the first odd label. -/
theorem firstHarmonicOddRemainder_mul_sq_lower (o : ℤ) (ho : o % 2 = 1) :
    403 / 880 ≤ firstHarmonicOddRemainder o * (o : ℝ) ^ 2 := by
  by_cases hlow : -5 ≤ o ∧ o ≤ 5
  · have hcases : o = -5 ∨ o = -3 ∨ o = -1 ∨ o = 1 ∨ o = 3 ∨ o = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [firstHarmonicOddRemainder, firstHarmonicOddCharge, firstHarmonicEvenAllocation]
  have hout : o ≤ -7 ∨ 7 ≤ o := by omega
  have hcost (e : ℤ) (he : e = o - 1 ∨ e = o + 1) :
      firstHarmonicOddCharge e o = 5 / 24 := by
    have hnz : e ≠ 0 := by omega
    have h₂ : ¬(e = 2 ∨ e = -2) := by omega
    have h₄ : ¬(e = 4 ∨ e = -4) := by omega
    norm_num [firstHarmonicOddCharge, firstHarmonicEvenAllocation, hnz, h₂, h₄]
  have hsquare : (49 : ℝ) ≤ (o : ℝ) ^ 2 := by
    rcases hout with hn | hp
    · have h : (o : ℝ) ≤ -7 := by exact_mod_cast hn
      nlinarith only [h, mul_nonneg (show 0 ≤ -(o : ℝ) - 7 by linarith)
        (show 0 ≤ -(o : ℝ) + 7 by linarith)]
    · have h : (7 : ℝ) ≤ (o : ℝ) := by exact_mod_cast hp
      nlinarith only [h, mul_nonneg (show 0 ≤ (o : ℝ) - 7 by linarith)
        (show 0 ≤ (o : ℝ) + 7 by linarith)]
  unfold firstHarmonicOddRemainder
  rw [hcost (o - 1) (Or.inl rfl), hcost (o + 1) (Or.inr rfl)]
  nlinarith only [hsquare]

/-- A first-harmonic edge with coefficient of modulus at most `h/4`
is bounded by the chosen even and odd Young weights. -/
theorem firstHarmonic_edge_le (e o : ℤ) (he : e ≠ 0) {h : ℝ} (hh : 0 ≤ h)
    {a : ℂ} (ha : ‖a‖ ≤ h / 4) (u v : ℂ) :
    2 * |(conj u * (a * v)).re| ≤
      h * (firstHarmonicEvenAllocation e o * ‖u‖ ^ 2 +
        firstHarmonicOddCharge e o * ‖v‖ ^ 2) := by
  let g := firstHarmonicEvenAllocation e o
  have hg : 0 < g := firstHarmonicEvenAllocation_pos e o
  have hcharge : firstHarmonicOddCharge e o = 1 / (16 * g) := by
    simp [firstHarmonicOddCharge, he, g]
  have hyoung : ‖u‖ * ‖v‖ / 2 ≤ g * ‖u‖ ^ 2 + (1 / (16 * g)) * ‖v‖ ^ 2 := by
    have hp : 0 < 16 * g := by positivity
    have hsq := sq_nonneg (4 * g * ‖u‖ - ‖v‖)
    have hc : (‖u‖ * ‖v‖ / 2 - g * ‖u‖ ^ 2) * (16 * g) ≤ ‖v‖ ^ 2 := by
      nlinarith only [hsq]
    have hbound := (le_div_iff₀ hp).mpr hc
    rw [show ‖v‖ ^ 2 / (16 * g) = (1 / (16 * g)) * ‖v‖ ^ 2 by ring] at hbound
    linarith only [hbound]
  have hcoeff : ‖u‖ * ‖a‖ * ‖v‖ ≤ ‖u‖ * (h / 4) * ‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) (norm_nonneg _)
  calc
    2 * |(conj u * (a * v)).re| ≤ 2 * ‖conj u * (a * v)‖ := by
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (‖u‖ * (h / 4) * ‖v‖) := by
      simpa only [norm_mul, Complex.norm_conj, ← mul_assoc] using
        mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0 : ℝ) ≤ 2)
    _ = h * (‖u‖ * ‖v‖ / 2) := by ring
    _ ≤ _ := by
      rw [hcharge]
      exact mul_le_mul_of_nonneg_left hyoung hh

/-- At a nonzero even row the two edge charges use at most its entire
diagonal budget, together with the specified charges on the odd neighbors. -/
theorem firstHarmonic_two_edges_le (e : ℤ) (he : e ≠ 0) {h : ℝ} (hh : 0 ≤ h)
    {left right : ℂ} (hleft : ‖left‖ ≤ h / 4) (hright : ‖right‖ ≤ h / 4) (u v w : ℂ) :
    2 * |(conj u * (left * v)).re| + 2 * |(conj u * (right * w)).re| ≤
      h * ((3 / 5) * ‖u‖ ^ 2 + firstHarmonicOddCharge e (e - 1) * ‖v‖ ^ 2 +
        firstHarmonicOddCharge e (e + 1) * ‖w‖ ^ 2) := by
  refine (add_le_add (firstHarmonic_edge_le e (e - 1) he hh hleft u v)
    (firstHarmonic_edge_le e (e + 1) he hh hright u w)).trans_eq ?_
  calc
    _ = h * ((firstHarmonicEvenAllocation e (e - 1) +
        firstHarmonicEvenAllocation e (e + 1)) * ‖u‖ ^ 2 +
        firstHarmonicOddCharge e (e - 1) * ‖v‖ ^ 2 +
        firstHarmonicOddCharge e (e + 1) * ‖w‖ ^ 2) := by ring
    _ = _ := by rw [firstHarmonicEvenAllocation_sum]

/-- The remaining odd diagonal controls the retained transverse potential
after the axial derivative is restored in physical units. -/
theorem firstHarmonic_oddPotential_le (o : ℤ) (ho : o % 2 = 1)
    {h H : ℝ} (hh : 0 ≤ h) (hH : 0 ≤ H) :
    Real.pi ^ 2 * ((403 / 220) * h + H / 5) ≤
      (h * firstHarmonicOddRemainder o + H / 20) * (2 * Real.pi * (o : ℝ)) ^ 2 := by
  have hodd : o ≠ 0 := by omega
  have hsq : (1 : ℤ) ≤ o ^ 2 := by have h := sq_pos_of_ne_zero hodd; omega
  have hsq' : (1 : ℝ) ≤ (o : ℝ) ^ 2 := by exact_mod_cast hsq
  have hmain := mul_le_mul_of_nonneg_left (firstHarmonicOddRemainder_mul_sq_lower o ho) hh
  have hextra := mul_le_mul_of_nonneg_left hsq' (show 0 ≤ H / 20 by positivity)
  calc
    _ = (4 * Real.pi ^ 2) * (h * (403 / 880) + H / 20) := by ring
    _ ≤ (4 * Real.pi ^ 2) * (h * (firstHarmonicOddRemainder o * (o : ℝ) ^ 2) +
        H / 20 * (o : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hmain (by simpa only [mul_one] using hextra))
        (by positivity)
    _ = _ := by ring

end PeriodicAcoustic.Class50
