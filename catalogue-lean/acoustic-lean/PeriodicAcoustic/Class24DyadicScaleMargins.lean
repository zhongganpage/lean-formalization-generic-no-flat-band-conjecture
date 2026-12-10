import PeriodicAcoustic.Class24DyadicDamping

/-! The dyadic cutoff loses a cubic collar in the quadratic term
and a quadratic collar in the linear tail term. Both retain uniform
positive lower bounds after normalization. -/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic.Class24

def dyadicQuadraticScale (j : ℕ) : ℝ := (2 : ℝ)^j/((j : ℝ)+1)^2

def dyadicCubicScale (j : ℕ) : ℝ := (2 : ℝ)^j/((j : ℝ)+2)^3

theorem dyadicCubicScale_pos (j : ℕ) : 0 < dyadicCubicScale j := by
  unfold dyadicCubicScale
  positivity

theorem dyadicCubicScale_le_quadratic (j : ℕ) :
    dyadicCubicScale j ≤ dyadicQuadraticScale j := by
  unfold dyadicCubicScale dyadicQuadraticScale
  have hj : 0 ≤ (j : ℝ) := by positivity
  apply div_le_div_of_nonneg_left (pow_nonneg (by norm_num) _) (by positivity)
  calc
    ((j : ℝ)+1)^2 ≤ ((j : ℝ)+2)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ ((j : ℝ)+2)^3 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem two_dyadicQuadraticScale_sub_succ_ge (j : ℕ) :
    2*dyadicCubicScale j ≤ 2*dyadicQuadraticScale j-dyadicQuadraticScale (j+1) := by
  let t : ℝ := j
  have ht : 0 ≤ t := by positivity
  have ht₁ : 0 < t+1 := by positivity
  have ht₂ : 0 < t+2 := by positivity
  have hDiff : 1/(t+2)^3 ≤ 1/(t+1)^2-1/(t+2)^2 := by
    have hd : 0 < (t+2)^4 := by positivity
    calc
      _ = (t+2)/(t+2)^4 := by field_simp [ht₂.ne']
      _ ≤ (t+2)/((t+1)^2*(t+2)^2) := by
        apply div_le_div_of_nonneg_left ht₂.le (by positivity)
        calc
          _ ≤ (t+2)^2*(t+2)^2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ ht₁.le (by linarith) _) (by positivity)
          _ = _ := by ring
      _ ≤ ((t+2)^2-(t+1)^2)/((t+1)^2*(t+2)^2) :=
        div_le_div_of_nonneg_right (by nlinarith only [ht]) (by positivity)
      _ = _ := by field_simp [ht₁.ne',ht₂.ne']
  change 2*((2 : ℝ)^j/(t+2)^3) ≤ 2*((2 : ℝ)^j/(t+1)^2)-
    (2 : ℝ)^(j+1)/(((j+1 : ℕ) : ℝ)+1)^2
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  have hCast : ((j : ℝ)+1)+1 = t+2 := by dsimp only [t]; ring
  rw [hCast]
  calc
    _ = (2*(2 : ℝ)^j)*(1/(t+2)^3) := by ring
    _ ≤ (2*(2 : ℝ)^j)*(1/(t+1)^2-1/(t+2)^2) :=
      mul_le_mul_of_nonneg_left hDiff (by positivity)
    _ = _ := by ring

theorem exists_pos_le_dyadicCubicScale :
    ∃ m > 0, ∀ j, m ≤ dyadicCubicScale j := by
  have hTiny : ∀ᶠ j : ℕ in atTop, ((j : ℝ)+2)^4/(2 : ℝ)^j < 1 :=
    (tendsto_order.1 tendsto_shifted_polynomial_div_dyadic).2 _ zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 hTiny
  let S : ℝ := 1+∑ i ∈ Finset.range N, (dyadicCubicScale i)⁻¹
  have hSum : 0 ≤ ∑ i ∈ Finset.range N, (dyadicCubicScale i)⁻¹ :=
    Finset.sum_nonneg fun i _ => inv_nonneg.mpr (dyadicCubicScale_pos i).le
  have hS : 0 < S := by dsimp only [S]; positivity
  refine ⟨S⁻¹,inv_pos.mpr hS,fun j => ?_⟩
  by_cases hj : j < N
  · have h := Finset.single_le_sum (fun i _ => inv_nonneg.mpr (dyadicCubicScale_pos i).le)
      (Finset.mem_range.mpr hj)
    have hS' : (dyadicCubicScale j)⁻¹ ≤ S :=
      h.trans (by dsimp only [S]; linarith)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (dyadicCubicScale_pos j)) hS'
  · have hj' : 1 ≤ dyadicCubicScale j := by
      unfold dyadicCubicScale
      apply (le_div_iff₀ (by positivity)).mpr
      rw [one_mul]
      have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mp (hN j (le_of_not_gt hj))
      rw [one_mul] at h
      refine (show ((j : ℝ)+2)^3 ≤ ((j : ℝ)+2)^4 by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) j])).trans h.le
    have hInv : S⁻¹ ≤ 1 := by
      simpa only [inv_one] using inv_anti₀ zero_lt_one (show 1 ≤ S by dsimp only [S]; linarith)
    exact hInv.trans hj'

end PeriodicAcoustic.Class24
