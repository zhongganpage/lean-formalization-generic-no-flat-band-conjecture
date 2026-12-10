import PeriodicAcoustic.Class66FullPerturbation

/-! The same-sign part of the divided matched pairing is independent
of the height. Opposite-sign terms have a bound from the second axial
Fourier moment divided by the height. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class67

open Class37 Class60 Class66

attribute [local instance] circleHaarMeasureSpace

def separatedEntry (a : ℝ) (B : ℤ → ℤ → ℂ) (n m : ℤ) : ℝ :=
  if axialMomentumSign a n = axialMomentumSign a m then
    axialMomentumSign a n * (axialMomentum a n + axialMomentum a m) * (B n m).re
  else 0

def separatedPairing (a : ℝ) (J : Finset ℤ) (B : ℤ → ℤ → ℂ) : ℝ :=
  ∑ n ∈ J, ∑ m ∈ J, separatedEntry a B n m

def halfPairing (a s : ℝ) (J : Finset ℤ) (B : ℤ → ℤ → ℂ) : ℝ :=
  let K := J.filter fun n => axialMomentumSign a n = s
  ∑ n ∈ K, ∑ m ∈ K, s * (axialMomentum a n + axialMomentum a m) * (B n m).re

theorem separatedPairing_eq_halves (a : ℝ) (J : Finset ℤ) (B : ℤ → ℤ → ℂ) :
    separatedPairing a J B = halfPairing a 1 J B + halfPairing a (-1) J B := by
  unfold separatedPairing halfPairing
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have hn : axialMomentumSign a n = 1 ∨ axialMomentumSign a n = -1 := by
    unfold axialMomentumSign
    split <;> simp
  rcases hn with hn | hn
  · have h : (1 : ℝ) ≠ -1 := by norm_num
    simp only [hn, ite_true, h, ite_false, add_zero]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : axialMomentumSign a m = 1 <;>
      simp [separatedEntry, hn, hm, eq_comm (a := (1 : ℝ))]
  · simp only [hn, ite_true, neg_ne_self.mpr one_ne_zero, ite_false, zero_add]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : axialMomentumSign a m = -1 <;>
      simp [separatedEntry, hn, hm, eq_comm (a := (-1 : ℝ))]

private theorem abs_product_sub_sq_le_of_opposite (a θ₀ : ℝ) (n m : ℤ)
    (h : axialMomentumSign a n ≠ axialMomentumSign a m) :
    |axialMomentum a n * axialMomentum a m - θ₀^2| ≤ ((n - m : ℤ) : ℝ)^2 + θ₀^2 := by
  let p := axialMomentum a n
  let q := axialMomentum a m
  have hpq : p * q ≤ 0 := by
    unfold axialMomentumSign at h
    by_cases hn : 0 ≤ p <;> by_cases hm : 0 ≤ q
    · exact False.elim (h (by simp [p, q, hn, hm]))
    · exact mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_ge hm)
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hm
    · exact False.elim (h (by simp [p, q, hn, hm]))
  have hd : ((n - m : ℤ) : ℝ) = p - q := by
    simp [p, q, axialMomentum]
  change |p * q - θ₀^2| ≤ _
  rw [hd, abs_of_nonpos (by linarith only [hpq, sq_nonneg θ₀])]
  nlinarith only [hpq, sq_nonneg p, sq_nonneg q]

def oppositeLagWeight (θ₀ : ℝ) (j : ℤ) : ℝ :=
  (j : ℝ)^2 + θ₀^2

theorem oppositeLagWeight_nonneg (θ₀ : ℝ) (j : ℤ) : 0 ≤ oppositeLagWeight θ₀ j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem abs_matchedEntry_sub_separated_le
    (a θ₀ θ : ℝ) (hθ : 0 < θ) (B : ℤ → ℤ → ℂ) (n m : ℤ) :
    |(matchedSignedFactor (axialMomentumSign a n) (axialMomentumSign a m)
      (axialMomentum a n) (axialMomentum a m) θ₀ θ * B n m).re - separatedEntry a B n m|
      ≤ (oppositeLagWeight θ₀ (n - m) / θ) * ‖B n m‖ := by
  rw [matchedSignedFactor_eq _ _ _ _ _ _ hθ.ne']
  by_cases hs : axialMomentumSign a n = axialMomentumSign a m
  · rw [separatedEntry, ite_eq_left hs, ← hs]
    have hEq : (axialMomentumSign a n + axialMomentumSign a n) / 2 = axialMomentumSign a n := by ring
    simpa [hEq, Complex.mul_re] using
      mul_nonneg (div_nonneg (oppositeLagWeight_nonneg θ₀ (n - m)) hθ.le) (norm_nonneg (B n m))
  · have hn : axialMomentumSign a n = 1 ∨ axialMomentumSign a n = -1 := by
      unfold axialMomentumSign
      split <;> simp
    have hm : axialMomentumSign a m = 1 ∨ axialMomentumSign a m = -1 := by
      unfold axialMomentumSign
      split <;> simp
    have hsum : axialMomentumSign a n + axialMomentumSign a m = 0 := by
      rcases hn with hn | hn <;> rcases hm with hm | hm <;> rw [hn, hm] at hs ⊢ <;> norm_num at *
    have hdiff : |(axialMomentumSign a m - axialMomentumSign a n) / 2| = 1 := by
      rcases hn with hn | hn <;> rcases hm with hm | hm <;> rw [hn, hm] at hs ⊢ <;> norm_num at *
    simp only [separatedEntry, hs, ite_false, sub_zero, hsum, zero_div, zero_mul,
      Complex.ofReal_zero, zero_add]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hθ, abs_mul, hdiff, one_mul]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff_of_pos_right hθ).mpr (abs_product_sub_sq_le_of_opposite a θ₀ n m hs))
      (norm_nonneg _)

theorem abs_matchedPairing_sub_separated_le
    (a θ₀ θ : ℝ) (hθ : 0 < θ) (J : Finset ℤ) (B : ℤ → ℤ → ℂ) (z e : ℤ → ℝ)
    (he : ∀ j, 0 ≤ e j)
    (hS : Summable fun j => oppositeLagWeight θ₀ j * e j)
    (hB : ∀ n m, ‖B n m‖ ≤ e (n - m) * z n * z m) :
    |matchedSignedAxialPairing a θ₀ θ J B - separatedPairing a J B| ≤
      ((∑' j, oppositeLagWeight θ₀ j * e j) / θ) * ∑ n ∈ J, z n ^ 2 := by
  let w (j : ℤ) := (oppositeLagWeight θ₀ j * e j) / θ
  have hw (j : ℤ) : 0 ≤ w j :=
    div_nonneg (mul_nonneg (oppositeLagWeight_nonneg _ _) (he j)) hθ.le
  have hwS : Summable w := hS.div_const θ
  let c (n m : ℤ) :=
    (matchedSignedFactor (axialMomentumSign a n) (axialMomentumSign a m)
      (axialMomentum a n) (axialMomentum a m) θ₀ θ * B n m).re - separatedEntry a B n m
  have hc (n m : ℤ) : |c n m| ≤ w (n - m) * z n * z m := by
    calc
      _ ≤ (oppositeLagWeight θ₀ (n - m) / θ) * ‖B n m‖ :=
        abs_matchedEntry_sub_separated_le a θ₀ θ hθ B n m
      _ ≤ (oppositeLagWeight θ₀ (n - m) / θ) * (e (n - m) * z n * z m) :=
        mul_le_mul_of_nonneg_left (hB n m) (div_nonneg (oppositeLagWeight_nonneg _ _) hθ.le)
      _ = _ := by dsimp only [w]; ring
  unfold matchedSignedAxialPairing separatedPairing
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  change |∑ n ∈ J, ∑ m ∈ J, c n m| ≤ _
  calc
    _ ≤ ∑ n ∈ J, |∑ m ∈ J, c n m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ J, ∑ m ∈ J, |c n m| :=
      Finset.sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ J, ∑ m ∈ J, w (n - m) * z n * z m :=
      Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => hc n m
    _ ≤ (∑' j, w j) * ((∑ n ∈ J, z n^2) + (∑ n ∈ J, z n^2)) / 2 :=
      finite_axial_lag_pairing_le J J w z z hw hwS
    _ = _ := by
      rw [show (∑' j, w j) = (∑' j, oppositeLagWeight θ₀ j * e j) / θ from tsum_div_const]
      ring

end PeriodicAcoustic.Class67
