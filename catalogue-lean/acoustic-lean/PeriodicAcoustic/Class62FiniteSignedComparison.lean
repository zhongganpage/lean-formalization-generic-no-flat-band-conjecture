import PeriodicAcoustic.Class62SignedDiagonal
import PeriodicAcoustic.Class59FiniteAxialReduction

/-! The exact pointwise comparison on a finite reflected axial support. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59

theorem signedComparisonWeight_center (s : Bool) :
    signedComparisonWeight (outerLabel s 0) = 1 := by
  have h (n : ℤ) (hn : n = -1 ∨ n = 0) : signedWeightMilli n = 1000 := by
    rcases hn with rfl | rfl <;> decide +kernel
  cases s
  · norm_num [outerLabel, signedComparisonWeight, h 0 (Or.inr rfl)]
  · norm_num [outerLabel, signedComparisonWeight, h (-1) (Or.inl rfl)]

theorem finiteReflectedSigned_ge_comparison_and_secondCenter
    (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (hCore : retainedPositiveLabels ⊆ S) (h4 : 4 ∈ S)
    (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (∑ n ∈ finiteReflectedAxialRows S, signedComparisonWeight n * ‖u n‖ ^ 2) +
        (secondCenterQuadratic y u).re ≤
      (∑ r ∈ finiteReflectedAxialRows S, ∑ m ∈ finiteReflectedAxialRows S,
        conj (u r) * fullSignedAxialEntry y r m * u m).re := by
  have h1 : (1 : ℤ) ∈ S := hCore (by simp [retainedPositiveLabels])
  have h2 : (2 : ℤ) ∈ S := hCore (by simp [retainedPositiveLabels])
  have h3 : (3 : ℤ) ∈ S := hCore (by simp [retainedPositiveLabels])
  have h0 : (0 : ℤ) ∉ S := by intro h; have := hS 0 h; omega
  rw [finiteReflectedSignedQuadratic_split S hS hCore, Complex.add_re, Complex.re_sum,
    sum_finiteReflectedAxialRows S hS]
  simp only [Finset.sum_insert h0, signedComparisonWeight_center, one_mul, Finset.sum_add_distrib]
  have hOuter := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) (fun s _ =>
    outerSigned_ge_diagonal_and_charge s y S hS h1 h2 h3 h4 (fun n => u (outerLabel s n)))
  simp only [Finset.sum_add_distrib] at hOuter
  have hCenter := remainingCenterQuadratic_with_outer_charge_ge y u
  simp only [remainingCenterQuadratic, Complex.sub_re] at hCenter
  simp only [Fintype.sum_bool, outerLabel, ite_true, Bool.false_eq_true, ite_false] at *
  norm_num only [Int.reduceNeg, Int.sub_zero, Int.reduceSub] at *
  linarith only [hOuter, hCenter]

end PeriodicAcoustic.Class62

