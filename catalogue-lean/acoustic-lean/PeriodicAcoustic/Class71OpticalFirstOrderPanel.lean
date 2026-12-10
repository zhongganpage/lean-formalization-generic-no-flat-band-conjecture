import PeriodicAcoustic.Class67SeparatedAxialPairing

/-! An axial first-order matrix entry loses one power of the axial
frequency to the difference of opposite-sign Fourier modes. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class71

open Class37 Class60

private theorem optical_opposite_axialMomentum_product_nonpos (a : ℝ) (n m : ℤ)
    (h : axialMomentumSign a n ≠ axialMomentumSign a m) :
    axialMomentum a n*axialMomentum a m ≤ 0 := by
  unfold axialMomentumSign at h
  by_cases hn : 0 ≤ axialMomentum a n <;> by_cases hm : 0 ≤ axialMomentum a m
  · exact False.elim (h (by simp [hn,hm]))
  · exact mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_ge hm)
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hm
  · exact False.elim (h (by simp [hn,hm]))

theorem optical_opposite_axialMomentum_abs_le (a : ℝ) (n m : ℤ)
    (h : axialMomentumSign a n ≠ axialMomentumSign a m) :
    |axialMomentum a m| ≤ |((n-m : ℤ) : ℝ)| := by
  have hProd := optical_opposite_axialMomentum_product_nonpos a n m h
  have hDiff : ((n-m : ℤ) : ℝ) = axialMomentum a n-axialMomentum a m := by
    simp [axialMomentum]
  rw [hDiff]
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs,sq_abs]
  nlinarith only [hProd,sq_nonneg (axialMomentum a n)]

theorem optical_axialSignDifference_mulMomentum_le (a : ℝ) (n m : ℤ) :
    |(axialMomentumSign a m-axialMomentumSign a n)*axialMomentum a m| ≤
      2*|((n-m : ℤ) : ℝ)| := by
  by_cases h : axialMomentumSign a n = axialMomentumSign a m
  · simpa only [h,sub_self,zero_mul,abs_zero] using
      mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (((n-m : ℤ) : ℝ)))
  · have hn : axialMomentumSign a n = 1 ∨ axialMomentumSign a n = -1 := by
      unfold axialMomentumSign
      split <;> simp
    have hm : axialMomentumSign a m = 1 ∨ axialMomentumSign a m = -1 := by
      unfold axialMomentumSign
      split <;> simp
    have habs : |axialMomentumSign a m-axialMomentumSign a n| = 2 := by
      rcases hn with hn | hn <;> rcases hm with hm | hm <;> rw [hn,hm] at h ⊢ <;> norm_num at *
    rw [abs_mul,habs]
    exact mul_le_mul_of_nonneg_left (optical_opposite_axialMomentum_abs_le a n m h) (by norm_num)

/-- The first-moment row envelope bounds the actual signed axial
derivative matrix on finite panels, uniformly over the panels. -/
theorem optical_axialFirstOrder_panel_le (a : ℝ) (I J : Finset ℤ)
    (B : ℤ → ℤ → ℂ) (x y e : ℤ → ℝ)
    (he : ∀ j, 0 ≤ e j)
    (hS : Summable (fun j : ℤ => |(j:ℝ)| * e j))
    (hB : ∀ n m, ‖B n m‖ ≤ e (n-m)*x n*y m) :
    ‖∑ n ∈ I, ∑ m ∈ J,
      (((axialMomentumSign a m-axialMomentumSign a n)*axialMomentum a m : ℝ) : ℂ)*B n m‖ ≤
      (∑' j : ℤ, (2*|(j:ℝ)|)*e j) * ((∑ n ∈ I, x n^2)+(∑ m ∈ J, y m^2))/2 := by
  let w (j : ℤ) := (2*|(j:ℝ)|)*e j
  have hw (j : ℤ) : 0 ≤ w j := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (he j)
  have hws : Summable w := by
    simpa only [w,mul_assoc] using hS.mul_left (2:ℝ)
  calc
    _ ≤ ∑ n ∈ I, ∑ m ∈ J,
        ‖(((axialMomentumSign a m-axialMomentumSign a n)*axialMomentum a m : ℝ) : ℂ)*B n m‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ n ∈ I, ∑ m ∈ J, w (n-m)*x n*y m := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro m _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ (2*|((n-m : ℤ) : ℝ)|)*(e (n-m)*x n*y m) :=
          mul_le_mul (optical_axialSignDifference_mulMomentum_le a n m) (hB n m)
            (norm_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
        _ = _ := by dsimp only [w]; ring
    _ ≤ _ := finite_axial_lag_pairing_le I J w x y hw hws

end PeriodicAcoustic.Class71

