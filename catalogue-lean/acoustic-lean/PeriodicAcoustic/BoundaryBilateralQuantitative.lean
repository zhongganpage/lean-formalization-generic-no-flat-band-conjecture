import PeriodicAcoustic.BoundaryBilateralTails
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Iterating the varying tail bounds gives a product estimate. For
Gaussian weights its exponent is cubic in the bilateral grading. -/

noncomputable section

open Set
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.BoundaryBilateral

open private tailSup norm_le_tailSup tailSup_le_norm tail_recurrence
  from PeriodicAcoustic.BoundaryBilateralTails

/-- The bound tracks the actual weight envelope at every interior cut. -/
theorem bilateral_coordinate_product_decay (w : ℤ → ℝ) (x : Seq) {ρ : ℝ}
    (hρ : 0 < ρ) (hRec : ∀ n : ℤ,
      (w (n-1) : ℂ)*x (n-1)+(w n : ℂ)*x (n+1) = -((ρ : ℂ)*x n))
    (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hW : ∀ j : ℕ, ∀ n : ℤ, j ≤ n.natAbs → |w n| ≤ ρ*q j/2)
    (N k : ℕ) {n : ℤ} (hn : N+k ≤ n.natAbs) :
    ‖x n‖ ≤ (∏ j ∈ Finset.range k, q (N+j))*‖x‖ := by
  apply (norm_le_tailSup x hn).trans
  clear hn n
  induction k with
  | zero => simpa only [Nat.add_zero, Finset.range_zero, Finset.prod_empty, one_mul] using tailSup_le_norm x N
  | succ k ih =>
    calc
      _ ≤ q (N+k)*tailSup x (N+k) := tail_recurrence w x hρ (hq _) hRec (N+k) (hW _)
      _ ≤ q (N+k)*((∏ j ∈ Finset.range k, q (N+j))*‖x‖) := mul_le_mul_of_nonneg_left ih (hq _)
      _ = _ := by rw [Finset.prod_range_succ]; ring

private theorem gaussianWeight_cutoff (j : ℕ) (n : ℤ) (hn : j ≤ n.natAbs) :
    |gaussianWeight n| ≤ Real.exp (-((j : ℝ)^2+1)) := by
  rw [abs_of_pos (gaussianWeight_pos n), gaussianWeight]
  apply Real.exp_le_exp.mpr
  have hnR : (j : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hn
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hnR 2
  rw [sq_abs] at hSq
  linarith

private theorem sum_square_add_one (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j : ℝ)^2+1)) =
      (k : ℝ)*((k : ℝ)-1)*(2*(k : ℝ)-1)/6+(k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- The Gaussian eigenvector has an explicit bilateral cubic envelope,
with the linear normalization contribution retained in the exponent. -/
theorem gaussian_bilateral_eigenvector_explicit_decay (x : Seq) {ρ : ℝ} (hρ : 0 < ρ)
    (hRec : ∀ n : ℤ,
      (gaussianWeight (n-1) : ℂ)*x (n-1)+(gaussianWeight n : ℂ)*x (n+1) = -((ρ : ℂ)*x n))
    (n : ℤ) :
    ‖x n‖ ≤ ‖x‖*Real.exp (Real.log (2/ρ)*(n.natAbs : ℝ)-
      ((n.natAbs : ℝ)*((n.natAbs : ℝ)-1)*(2*(n.natAbs : ℝ)-1)/6+(n.natAbs : ℝ))) := by
  let q (j : ℕ) := (2/ρ)*Real.exp (-((j : ℝ)^2+1))
  have hq (j : ℕ) : 0 ≤ q j := by dsimp [q]; positivity
  have hW (j : ℕ) (m : ℤ) (hm : j ≤ m.natAbs) : |gaussianWeight m| ≤ ρ*q j/2 := by
    refine (gaussianWeight_cutoff j m hm).trans_eq ?_
    dsimp only [q]
    field_simp [hρ.ne']
  let k := n.natAbs
  have hProd (m : ℕ) :
      (∏ j ∈ Finset.range m, q j) =
        Real.exp (Real.log (2/ρ)*(m : ℝ)-(∑ j ∈ Finset.range m, ((j : ℝ)^2+1))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, Nat.cast_succ]
      rw [show q m = Real.exp (Real.log (2/ρ)-((m : ℝ)^2+1)) by
        change (2/ρ)*Real.exp (-((m : ℝ)^2+1)) = _
        rw [Real.exp_sub,Real.exp_log (by positivity),Real.exp_neg,div_eq_mul_inv (2/ρ)]]
      rw [← Real.exp_add]
      congr 1
      ring
  have h := bilateral_coordinate_product_decay gaussianWeight x hρ hRec q hq hW
    0 k (show 0+k ≤ n.natAbs from by simp [k])
  simp only [Nat.zero_add] at h
  rw [hProd, sum_square_add_one, mul_comm] at h
  exact h

/-- In both grading directions the explicit envelope eventually has a
pure cubic negative exponent. -/
theorem gaussian_bilateral_eigenvector_eventual_cubic_decay (x : Seq) {ρ : ℝ} (hρ : 0 < ρ)
    (hRec : ∀ n : ℤ,
      (gaussianWeight (n-1) : ℂ)*x (n-1)+(gaussianWeight n : ℂ)*x (n+1) = -((ρ : ℂ)*x n)) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs →
      ‖x n‖ ≤ ‖x‖*Real.exp (-((n.natAbs : ℝ)^3)/24) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (24*|Real.log (2/ρ)|))
  refine ⟨N,fun n hn => ?_⟩
  let k := (n.natAbs : ℝ)
  have hkN : (N : ℝ) ≤ k := by
    change (N : ℝ) ≤ (n.natAbs : ℝ)
    exact_mod_cast hn
  have hk2 : 2 ≤ k := (le_max_left _ _).trans (hN.le.trans hkN)
  have hkLog : 24*|Real.log (2/ρ)| ≤ k := (le_max_right _ _).trans (hN.le.trans hkN)
  have hk0 : 0 ≤ k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hkk : k ≤ k^2 := by nlinarith only [mul_nonneg hk0 (sub_nonneg.mpr hk1)]
  have hL : Real.log (2/ρ)*k ≤ k^3/24 := by
    have hc : Real.log (2/ρ) ≤ k^2/24 := by linarith only [le_abs_self (Real.log (2/ρ)),hkLog,hkk]
    nlinarith only [mul_le_mul_of_nonneg_right hc hk0]
  have hPoly : k^3/12 ≤ k*(k-1)*(2*k-1)/6+k := by
    have h1 : k/2 ≤ k-1 := by linarith
    have h2 : k ≤ 2*k-1 := by linarith
    have h3 := mul_le_mul h1 h2 hk0 (show 0 ≤ k-1 by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left h3 hk0,hk0]
  refine (gaussian_bilateral_eigenvector_explicit_decay x hρ hRec n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
  apply Real.exp_le_exp.mpr
  change Real.log (2/ρ)*k-(k*(k-1)*(2*k-1)/6+k) ≤ -(k^3)/24
  linarith only [hL,hPoly]


end PeriodicAcoustic.BoundaryBilateral
