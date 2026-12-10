import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The square of the truncated half-binomial polynomial matches 1+X
exactly through the truncation order, with a quantitative remaining tail. -/

noncomputable section

open scoped BigOperators Polynomial PowerSeries

namespace PeriodicAcoustic.Class53

private def halfBinomialSeries : ℝ⟦X⟧ :=
  PowerSeries.binomialSeries ℝ (1/2 : ℝ)

/-- Keeping powers 0 through N of the square-root binomial series. -/
def halfBinomialTruncation (N : ℕ) : ℝ[X] :=
  PowerSeries.trunc (N+1) halfBinomialSeries

/-- The polynomial error in the square-root approximation to 1+X. -/
def halfBinomialSquareError (N : ℕ) : ℝ[X] :=
  (halfBinomialTruncation N)^2-(1+Polynomial.X)

private theorem halfBinomialSeries_square :
    halfBinomialSeries*halfBinomialSeries = 1+PowerSeries.X := by
  unfold halfBinomialSeries
  rw [← PowerSeries.binomialSeries_add,
    show (1/2 : ℝ)+1/2 = ((1 : ℕ) : ℝ) by norm_num,
    PowerSeries.binomialSeries_nat, pow_one]

/-- Every coefficient at or below the approximation order cancels exactly. -/
theorem halfBinomialSquareError_coeff_zero_of_le {N k : ℕ} (h : k ≤ N) :
    (halfBinomialSquareError N).coeff k = 0 := by
  have hMul := PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc halfBinomialSeries
    halfBinomialSeries (show k < N+1 by omega)
  change _ = PowerSeries.coeff k
    ((halfBinomialTruncation N : ℝ⟦X⟧)*(halfBinomialTruncation N : ℝ⟦X⟧)) at hMul
  have hSquare : ((halfBinomialTruncation N*halfBinomialTruncation N : ℝ[X]) : ℝ⟦X⟧) =
      (halfBinomialTruncation N : ℝ⟦X⟧)*(halfBinomialTruncation N : ℝ⟦X⟧) := by simp
  have hLinear : ((1+Polynomial.X : ℝ[X]) : ℝ⟦X⟧) = 1+PowerSeries.X := by simp
  rw [halfBinomialSeries_square, ← hLinear, ← hSquare, Polynomial.coeff_coe,
    Polynomial.coeff_coe] at hMul
  rw [halfBinomialSquareError, Polynomial.coeff_sub, pow_two, ← hMul, sub_self]

private theorem halfBinomialTruncation_natDegree (N : ℕ) :
    (halfBinomialTruncation N).natDegree ≤ N :=
  Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt halfBinomialSeries N)

/-- The squared truncation introduces no coefficient above degree 2N. -/
theorem halfBinomialSquareError_coeff_zero_of_gt {N k : ℕ} (hN : 1 ≤ N) (hk : 2*N < k) :
    (halfBinomialSquareError N).coeff k = 0 := by
  have hD : ((halfBinomialTruncation N)^2).natDegree ≤ 2*N := by
    rw [pow_two]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h := halfBinomialTruncation_natDegree N
    omega
  rw [halfBinomialSquareError, Polynomial.coeff_sub,
    Polynomial.coeff_eq_zero_of_natDegree_lt (hD.trans_lt hk)]
  simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    show k ≠ 0 by omega, show (1 : ℕ) ≠ k by omega]

/-- The exact error consists of degrees N+1 through 2N. -/
theorem halfBinomialSquareError_eq_tail (N : ℕ) (hN : 1 ≤ N) :
    halfBinomialSquareError N =
      ∑ k ∈ Finset.Ico (N+1) (2*N+1),
        Polynomial.monomial k ((halfBinomialSquareError N).coeff k) := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases h : k ∈ Finset.Ico (N+1) (2*N+1)
  · simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', h, ite_true]
  · have hZero : (halfBinomialSquareError N).coeff k = 0 := by
      rw [Finset.mem_Ico] at h
      rcases (show k ≤ N ∨ 2*N < k by omega) with hk | hk
      · exact halfBinomialSquareError_coeff_zero_of_le hk
      · exact halfBinomialSquareError_coeff_zero_of_gt hN hk
    simp only [hZero, Polynomial.coeff_monomial, Finset.sum_ite_eq', h, ite_false]

private theorem abs_half_choose_le_one (k : ℕ) : |Ring.choose (1/2 : ℝ) k| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Ring.choose_smul_choose (1/2 : ℝ) (n := k+1) (k := k) (Nat.le_succ k)
    rw [Nat.choose_succ_self_right, show k+1-k = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    have hAbs := congrArg abs h
    have hNonneg : (0 : ℝ) ≤ (k : ℝ)+1 := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hNonneg] at hAbs
    have hFactor : |(1/2 : ℝ)-(k : ℝ)| ≤ (k : ℝ)+1 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      apply abs_le.mpr
      constructor <;> linarith only [hk]
    have hp := mul_le_mul ih hFactor (abs_nonneg _) zero_le_one
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (k : ℝ)+1 by positivity)
    rw [hAbs, mul_one]
    simpa only [one_mul] using hp

theorem halfBinomialTruncation_coeff_abs_le (N k : ℕ) :
    |(halfBinomialTruncation N).coeff k| ≤ 1 := by
  rw [halfBinomialTruncation, PowerSeries.coeff_trunc]
  split
  · simpa [halfBinomialSeries, PowerSeries.binomialSeries_coeff] using abs_half_choose_le_one k
  · simp

/-- Above the linear degrees, the error coefficients are bounded by the
number of terms in the binomial convolution. -/
theorem halfBinomialSquareError_coeff_abs_le (N k : ℕ) (hk : 1 < k) :
    |(halfBinomialSquareError N).coeff k| ≤ k+1 := by
  rw [halfBinomialSquareError, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X]
  simp only [show k ≠ 0 by omega, show (1 : ℕ) ≠ k by omega,
    ite_false, zero_add, sub_zero, pow_two, Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ Finset.antidiagonal k, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul]
      exact mul_le_one₀ (halfBinomialTruncation_coeff_abs_le N p.1) (abs_nonneg _)
        (halfBinomialTruncation_coeff_abs_le N p.2)
    _ = _ := by simp [Finset.Nat.card_antidiagonal]

end PeriodicAcoustic.Class53
