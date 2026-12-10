import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! Exact integer Fourier cutoffs and their count difference for the
periodic comparison on each cut circle. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class41

/-- The periodic Fourier modes with kinetic energy at most the given
cutoff. The scale is the reciprocal spacing of the momenta. -/
def cutCircleModes (scale cutoff : ℝ) : Finset ℤ :=
  if 0 ≤ cutoff then
    Finset.Icc (-⌊scale*Real.sqrt cutoff⌋) ⌊scale*Real.sqrt cutoff⌋
  else ∅

/-- This closed cutoff includes both endpoints, including the zero
mode exactly at the bottom of the comparison spectrum. -/
theorem mem_cutCircleModes_iff {scale cutoff : ℝ} (hs : 0 < scale) (n : ℤ) :
    n ∈ cutCircleModes scale cutoff ↔ (n:ℝ)^2 ≤ scale^2*cutoff := by
  unfold cutCircleModes
  by_cases hc : 0 ≤ cutoff
  · rw [ite_eq_left hc,Finset.mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]
    rw [← sq_le_sq₀ (abs_nonneg (n:ℝ)) (mul_nonneg hs.le (Real.sqrt_nonneg _)),
      sq_abs,mul_pow,Real.sq_sqrt hc]
  · rw [ite_eq_right hc]
    exact iff_of_false (Finset.notMem_empty n)
      (not_le.mpr ((mul_neg_of_pos_of_neg (sq_pos_of_pos hs) (lt_of_not_ge hc)).trans_le (sq_nonneg _)))

theorem mem_cutCircleModes_iff_div_sq {scale cutoff : ℝ} (hs : 0 < scale) (n : ℤ) :
    n ∈ cutCircleModes scale cutoff ↔ ((n:ℝ)/scale)^2 ≤ cutoff := by
  rw [mem_cutCircleModes_iff hs,div_pow,div_le_iff₀ (sq_pos_of_pos hs),mul_comm cutoff]

/-- Rounding the positive square-root radius costs at most one on
each side of the periodic mode count. -/
theorem cutCircleModes_card_bounds {scale : ℝ} (hs : 0 ≤ scale) (cutoff : ℝ) :
    2*scale*Real.sqrt cutoff-1 ≤ ((cutCircleModes scale cutoff).card:ℝ) ∧
      ((cutCircleModes scale cutoff).card:ℝ) ≤ 2*scale*Real.sqrt cutoff+1 := by
  unfold cutCircleModes
  by_cases hc : 0 ≤ cutoff
  · rw [ite_eq_left hc]
    let t := scale*Real.sqrt cutoff
    have ht : 0 ≤ t := mul_nonneg hs (Real.sqrt_nonneg _)
    have hfloor : 0 ≤ ⌊t⌋ := Int.le_floor.mpr (by exact_mod_cast ht)
    have hcardInt : ((Finset.Icc (-(⌊t⌋ : ℤ)) ⌊t⌋).card : ℤ) = 2*⌊t⌋+1 := by
      rw [Int.card_Icc_of_le (a := -⌊t⌋) (b := ⌊t⌋) (by omega)]
      omega
    have hcard : ((Finset.Icc (-(⌊t⌋ : ℤ)) ⌊t⌋).card : ℝ) = 2*(⌊t⌋:ℝ)+1 := by
      exact_mod_cast hcardInt
    have hlo := Int.lt_floor_add_one t
    have hhi := Int.floor_le t
    simp only [mul_assoc]
    change 2*t-1 ≤ ((Finset.Icc (-(⌊t⌋ : ℤ)) ⌊t⌋).card:ℝ) ∧
      ((Finset.Icc (-(⌊t⌋ : ℤ)) ⌊t⌋).card:ℝ) ≤ 2*t+1
    rw [hcard]
    constructor <;> linarith
  · rw [ite_eq_right hc,Finset.card_empty,Nat.cast_zero,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hc)]
    constructor <;> linarith

private theorem sqrt_le_sqrt_add_sqrt_diff {x y : ℝ} (hxy : x ≤ y) :
    Real.sqrt y ≤ Real.sqrt x+Real.sqrt (y-x) := by
  have hmax : max y 0 ≤ max x 0+(y-x) := by
    apply max_le
    · linarith only [le_max_left x 0]
    · positivity
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  nlinarith only [Real.sq_sqrt' (x := y),Real.sq_sqrt' (x := x),
    Real.sq_sqrt (sub_nonneg.mpr hxy),hmax,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg (y-x))]

/-- Each interval costs at most two rounding modes in addition to
the difference of its two square-root radii. This holds even when
one or both comparison energies lie below their constant potential. -/
theorem cutCircleModes_window_card_le {scale lo hi : ℝ} (hs : 0 ≤ scale) (h : lo ≤ hi) :
    ((cutCircleModes scale hi).card:ℝ) ≤
      ((cutCircleModes scale lo).card:ℝ)+2*scale*Real.sqrt (hi-lo)+2 := by
  obtain ⟨hlo,_⟩ := cutCircleModes_card_bounds hs lo
  obtain ⟨_,hhi⟩ := cutCircleModes_card_bounds hs hi
  have hr := mul_le_mul_of_nonneg_left (sqrt_le_sqrt_add_sqrt_diff h)
    (show 0 ≤ 2*scale by positivity)
  linarith

end PeriodicAcoustic.Class41
