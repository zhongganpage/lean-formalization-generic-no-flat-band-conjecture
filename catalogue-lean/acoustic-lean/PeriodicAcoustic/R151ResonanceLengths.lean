import Mathlib.Tactic

/-! Exact first accessible geometric zeros for the two angular generators. -/

namespace PeriodicAcoustic.Remark151

/-- Include endpoint zeros of the literal contrast `1/10` cosine multiplier. -/
def plusZero (x z : ℤ) : Prop := (x ≠ 0 ∨ z ≠ 0) ∧ 10 * |x+z| ≤ |x-z|

def minusZero (x z : ℤ) : Prop := plusZero x (-z)

/-- The unique generator coordinates for `(1,0)` and `(N,1)` are `(x-N*z,z)`. -/
def twoGeneratorWordCost (N x z : ℤ) : ℤ := |x-N*z| + |z|

theorem twoGenerator_coordinates (N x z : ℤ) :
    ∃! c : ℤ × ℤ, c.1+c.2*N = x ∧ c.2 = z := by
  refine ⟨(x-N*z,z), ⟨by dsimp; ring, rfl⟩, ?_⟩
  rintro ⟨p,q⟩ ⟨hp,hq⟩
  dsimp at hp hq ⊢
  subst q
  exact Prod.ext (by dsimp; linear_combination hp) rfl

theorem plusZero_iff_opposite (x z : ℤ) : plusZero x z ↔
    (x < 0 ∧ 0 < z ∧ 9*z ≤ -11*x ∧ -9*x ≤ 11*z) ∨
    (0 < x ∧ z < 0 ∧ -9*z ≤ 11*x ∧ 9*x ≤ -11*z) := by
  unfold plusZero
  constructor
  · rintro ⟨hn, hz⟩
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 z with hz₀ | hz₀
    · rw [abs_of_nonneg (by omega : 0 ≤ x+z)] at hz
      rcases le_or_gt 0 (x-z) with hp | hp
      · rw [abs_of_nonneg hp] at hz; omega
      · rw [abs_of_neg hp] at hz; omega
    · rw [abs_of_nonneg (by omega : 0 ≤ x-z)] at hz
      have hL := neg_le_abs (x+z)
      have hR := le_abs_self (x+z)
      omega
    · rw [abs_of_neg (by omega : x-z < 0)] at hz
      have hL := neg_le_abs (x+z)
      have hR := le_abs_self (x+z)
      omega
    · rw [abs_of_neg (by omega : x+z < 0)] at hz
      rcases le_or_gt 0 (x-z) with hp | hp
      · rw [abs_of_nonneg hp] at hz; omega
      · rw [abs_of_neg hp] at hz; omega
  · intro h
    constructor
    · rcases h with h|h <;> omega
    · rcases h with ⟨hx,hz,h₁,h₂⟩|⟨hx,hz,h₁,h₂⟩
      · rw [abs_of_neg (by omega : x-z < 0)]
        have hw : |x+z| ≤ (-(x-z))/10 := abs_le.mpr (by omega)
        omega
      · rw [abs_of_nonneg (by omega : 0 ≤ x-z)]
        have hw : |x+z| ≤ (x-z)/10 := abs_le.mpr (by omega)
        omega

theorem plusZero_neg (x z : ℤ) : plusZero (-x) (-z) ↔ plusZero x z := by
  rw [plusZero_iff_opposite, plusZero_iff_opposite]
  omega

theorem minusZero_neg (x z : ℤ) : minusZero (-x) (-z) ↔ minusZero x z := by
  simpa only [minusZero, neg_neg] using plusZero_neg x (-z)

theorem twoGeneratorWordCost_neg (N x z : ℤ) :
    twoGeneratorWordCost N (-x) (-z) = twoGeneratorWordCost N x z := by
  unfold twoGeneratorWordCost
  rw [show -x-N*(-z) = -(x-N*z) by ring, abs_neg, abs_neg]

private theorem first_plus_positive (N x z : ℤ) (hN : 3 ≤ N) (hx : x < 0) (hz : 0 < z) :
    N+2 ≤ twoGeneratorWordCost N x z ∧
    (twoGeneratorWordCost N x z = N+2 ↔ x = -1 ∧ z = 1) := by
  have hNz : N ≤ N*z := by simpa using mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ N by omega)
  have h₂Nz (hz₂ : 2 ≤ z) : 2*N ≤ N*z := by
    simpa only [mul_comm 2 N] using mul_le_mul_of_nonneg_left hz₂ (show 0 ≤ N by omega)
  rw [twoGeneratorWordCost, abs_of_pos hz, abs_of_neg (by omega : x-N*z < 0)]
  constructor
  · omega
  · constructor
    · intro h
      have : ¬2 ≤ z := fun hz₂ => by have := h₂Nz hz₂; omega
      have hzone : z = 1 := by omega
      subst z
      simp only [mul_one] at h
      omega
    · rintro ⟨rfl,rfl⟩
      ring

theorem first_plus_geometric_zero (N x z : ℤ) (hN : 3 ≤ N) (h : plusZero x z) :
    N+2 ≤ twoGeneratorWordCost N x z ∧
    (twoGeneratorWordCost N x z = N+2 ↔ (x = -1 ∧ z = 1) ∨ (x = 1 ∧ z = -1)) := by
  rcases (plusZero_iff_opposite x z).mp h with ⟨hx,hz,_,_⟩|⟨hx,hz,_,_⟩
  · obtain ⟨hl,he⟩ := first_plus_positive N x z hN hx hz
    exact ⟨hl, by rw [he]; omega⟩
  · obtain ⟨hl,he⟩ := first_plus_positive N (-x) (-z) hN (by omega) (by omega)
    rw [twoGeneratorWordCost_neg] at hl he
    exact ⟨hl, by rw [he]; omega⟩

private theorem first_minus_positive (N x z : ℤ) (hN : 3 ≤ N) (hz : 0 < z)
    (h : minusZero x z) :
    N ≤ twoGeneratorWordCost N x z ∧
    (twoGeneratorWordCost N x z = N ↔ x = 1 ∧ z = 1) := by
  have h' := (plusZero_iff_opposite x (-z)).mp h
  have hx : 0 < x := by omega
  have hratio : 9*x ≤ 11*z := by omega
  have hNz : 3*z ≤ N*z := mul_le_mul_of_nonneg_right hN hz.le
  rw [twoGeneratorWordCost, abs_of_pos hz, abs_of_nonpos (by omega : x-N*z ≤ 0)]
  rcases eq_or_lt_of_le (show 1 ≤ z by omega) with he|hlt
  · have hz₁ : z = 1 := by omega
    have hx₁ : x = 1 := by omega
    subst z
    subst x
    simp only [mul_one, and_true, iff_true]
    omega
  · have htwice : 2*(N-1) ≤ (N-1)*z := by
      simpa only [mul_comm 2 (N-1)] using
        mul_le_mul_of_nonneg_left (show 2 ≤ z by omega) (show 0 ≤ N-1 by omega)
    have hexpand : (N-1)*z = N*z-z := by ring
    rw [hexpand] at htwice
    have hn : N < -(x-N*z)+z := by omega
    omega

theorem first_minus_geometric_zero (N x z : ℤ) (hN : 3 ≤ N) (h : minusZero x z) :
    N ≤ twoGeneratorWordCost N x z ∧
    (twoGeneratorWordCost N x z = N ↔ (x = 1 ∧ z = 1) ∨ (x = -1 ∧ z = -1)) := by
  rcases lt_trichotomy z 0 with hz|rfl|hz
  · obtain ⟨hl,he⟩ := first_minus_positive N (-x) (-z) hN (by omega) ((minusZero_neg x z).mpr h)
    rw [twoGeneratorWordCost_neg] at hl he
    exact ⟨hl, by rw [he]; omega⟩
  · have c := (plusZero_iff_opposite x 0).mp (by simpa only [minusZero, neg_zero] using h)
    omega
  · obtain ⟨hl,he⟩ := first_minus_positive N x z hN hz h
    exact ⟨hl, by rw [he]; omega⟩

theorem first_geometric_zeros_attained (N : ℤ) (hN : 3 ≤ N) :
    plusZero (-1) 1 ∧ twoGeneratorWordCost N (-1) 1 = N+2 ∧
    minusZero 1 1 ∧ twoGeneratorWordCost N 1 1 = N := by
  have hp : plusZero (-1) 1 := by unfold plusZero; decide
  have hm : minusZero 1 1 := by unfold minusZero plusZero; decide
  exact ⟨hp, (first_plus_geometric_zero N (-1) 1 hN hp).2.mpr (Or.inl ⟨rfl,rfl⟩),
    hm, (first_minus_geometric_zero N 1 1 hN hm).2.mpr (Or.inl ⟨rfl,rfl⟩)⟩


end PeriodicAcoustic.Remark151
