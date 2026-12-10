import PeriodicAcoustic.Class62OuterSquareOutputs
import PeriodicAcoustic.Class62PreliminaryCertificate

/-! The two retained dominant-square pairs meet the literal Class 62
diagonal bounds once the first-harmonic charges have been allocated. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59

/-- The first five pair weights and the exact linear exterior weight. -/
def signedComparisonWeight (n : ℤ) : ℝ :=
  if -5 ≤ n ∧ n ≤ 4 then (signedWeightMilli n : ℝ) / 1000
  else (1/25) * |axialMomentumReal n|

theorem signedComparisonWeight_nonneg (n : ℤ) : 0 ≤ signedComparisonWeight n := by
  unfold signedComparisonWeight
  split <;> positivity

private theorem comparison_outerLabel (s : Bool) {n : ℤ} (hn : 1 ≤ n) :
    signedComparisonWeight (outerLabel s n) = signedComparisonWeight n := by
  cases s
  · rfl
  · have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hBand : (-5 ≤ -1-n ∧ -1-n ≤ 4) ↔ -5 ≤ n ∧ n ≤ 4 := by omega
    have hSign : ¬ 0 ≤ -1-n := by omega
    have heq : axialMomentumReal (-1-n) = -axialMomentumReal n := by
      simp only [axialMomentumReal, Int.cast_sub, Int.cast_neg, Int.cast_one]
      ring
    have hp' : 0 ≤ n := by omega
    simp only [outerLabel, ite_true, signedComparisonWeight, hBand, heq, abs_neg]
    split
    · have hr : -1 - (-1 - n) = n := by omega
      simp only [signedWeightMilli, ite_eq_right hSign, ite_eq_left hp', hr]
    · rfl

private theorem sum_positive_core (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n)
    (h1 : 1 ∈ S) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h4 : 4 ∈ S) (f : ℤ → ℝ) :
    (∑ n ∈ S, f n) = f 1 + f 2 + f 3 + f 4 + ∑ n ∈ S.filter (fun n => 4 < n), f n := by
  let F := S.filter (fun n => 4 < n)
  have hRep : S = insert 1 (insert 2 (insert 3 (insert 4 F))) := by
    ext n
    simp only [Finset.mem_insert, F, Finset.mem_filter]
    constructor
    · intro hn
      have h := hS n hn
      by_cases hN : 4 < n
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hn,hN⟩)))
      · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        tauto
    · rintro (rfl | rfl | rfl | rfl | h)
      exacts [h1,h2,h3,h4,h.1]
  have h5 (n : ℤ) (hn : n ∈ F) : 4 < n := (Finset.mem_filter.mp hn).2
  have hn1 : (1 : ℤ) ∉ insert 2 (insert 3 (insert 4 F)) := by
    intro h
    simp only [Finset.mem_insert] at h
    rcases h with (h | h | h | h)
    exacts [by omega, by omega, by omega, by have := h5 1 h; omega]
  have hn2 : (2 : ℤ) ∉ insert 3 (insert 4 F) := by
    intro h
    simp only [Finset.mem_insert] at h
    rcases h with (h | h | h)
    exacts [by omega, by omega, by have := h5 2 h; omega]
  have hn3 : (3 : ℤ) ∉ insert 4 F := by
    intro h
    simp only [Finset.mem_insert] at h
    rcases h with h | h
    exacts [by omega, by have := h5 3 h; omega]
  have hn4 : (4 : ℤ) ∉ F := by intro h; exact (lt_irrefl _) (h5 4 h)
  conv_lhs => rw [hRep]
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_insert hn4]
  ring

private theorem norm_phaseOnSide (s : Bool) (y : Class43.TransverseCell) :
    ‖retainedSquarePhaseOnSide 0 s y‖ = 1 := by
  cases s <;> simp [retainedSquarePhaseOnSide, retainedSquarePhase]

private theorem norm_sub_norm_sq_le_add (z w : ℂ) :
    (‖z‖ - ‖w‖) ^ 2 ≤ ‖z+w‖ ^ 2 := by
  have hz := norm_add_le (z+w) (-w)
  have hw := norm_add_le (z+w) (-z)
  rw [add_neg_cancel_right, norm_neg] at hz
  rw [add_comm z w, add_neg_cancel_right, norm_neg, add_comm w z] at hw
  have h1 : 0 ≤ ‖z+w‖ - (‖z‖ - ‖w‖) := by linarith
  have h2 : 0 ≤ ‖z+w‖ + (‖z‖ - ‖w‖) := by linarith
  nlinarith only [mul_nonneg h1 h2]

private theorem firstOuterPair_gain (z w c : ℂ) (hc : ‖c‖ = 1) :
    (434/1000 : ℝ) * ‖w‖ ^ 2 + (1/4) * ‖z‖ ^ 2 ≤
      (55/100) * ‖w‖ ^ 2 + (14/100) * ‖z‖ ^ 2 + (245/100) * ‖z+c*w‖ ^ 2 := by
  have h := norm_sub_norm_sq_le_add z (c*w)
  rw [norm_mul, hc, one_mul] at h
  have hs := sq_nonneg ((2566/1000 : ℝ) * ‖w‖ - (245/100) * ‖z‖)
  nlinarith only [h, hs, sq_nonneg ‖z‖]

private theorem secondOuterPair_gain (z w c : ℂ) (hc : ‖c‖ = 1) :
    (1391/1000 : ℝ) * ‖w‖ ^ 2 + (35/100) * ‖z‖ ^ 2 ≤
      (157/100) * ‖w‖ ^ 2 + (18/100) * ‖z‖ ^ 2 + (343/100) * ‖z+c*w‖ ^ 2 := by
  have h := norm_sub_norm_sq_le_add z (c*w)
  rw [norm_mul, hc, one_mul] at h
  have hs := sq_nonneg ((3609/1000 : ℝ) * ‖w‖ - (343/100) * ‖z‖)
  nlinarith only [h, hs, sq_nonneg ‖z‖]

private theorem selectedOutput_sum (s : Bool) (y : Class43.TransverseCell) (S : Finset ℤ)
    (hS : ∀ n ∈ S, 1 ≤ n) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h4 : 4 ∈ S)
    (u : ℤ → ℂ) :
    (∑ a : Fin 3, ∑ o ∈ selectedOuterOutputs a, outerSquareWeight a o y *
        ‖∑ n ∈ S, outerSquareRowValue a s y o n * u n‖ ^ 2) =
      (49/100 : ℝ) * ‖u 1‖ ^ 2 + (147/100) * ‖u 2‖ ^ 2 +
      (245/100) * ‖u 3 + retainedSquarePhaseOnSide 0 s y * u 1‖ ^ 2 +
      (343/100) * ‖u 4 + retainedSquarePhaseOnSide 0 s y * u 2‖ ^ 2 +
      (1/2) * axialCosineLoss y * ‖u 1‖ ^ 2 := by
  have hh (n : ℤ) (hn : n < 1) : n ∉ S := fun h => (not_le_of_gt hn) (hS n h)
  have h0 := hh 0 (by norm_num)
  have hneg := hh (-1) (by norm_num)
  rw [Fin.sum_univ_three]
  simp only [outerSquareRowSum_eq]
  norm_num [selectedOuterOutputs, Finset.sum_insert, Fin.ext_iff, outerSquareWeight,
    retainedSquareCoeff, retainedSquareDegree, Matrix.cons_val_two, axialMomentumReal, h0, hneg, h1, h2, h3, h4]
  ring

theorem outerSigned_ge_diagonal_and_charge (s : Bool) (y : Class43.TransverseCell)
    (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (h3 : 3 ∈ S)
    (h4 : 4 ∈ S) (u : ℤ → ℂ) :
    (∑ n ∈ S, signedComparisonWeight (outerLabel s n) * ‖u n‖ ^ 2) +
      (4/5 : ℝ) * axialCosineLoss y * ‖u 1‖ ^ 2 ≤
      (∑ n ∈ S, ∑ m ∈ S, conj (u n) * fullSignedAxialEntry y
        (outerLabel s n) (outerLabel s m) * u m).re := by
  refine le_trans ?_ (outerSigned_ge_selected s y S hS u)
  have hWeight : (∑ n ∈ S, signedComparisonWeight (outerLabel s n) * ‖u n‖ ^ 2) =
      ∑ n ∈ S, signedComparisonWeight n * ‖u n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [comparison_outerLabel s (hS n hn)]
  rw [hWeight, selectedOutput_sum s y S hS h1 h2 h3 h4,
    sum_positive_core S hS h1 h2 h3 h4 (fun n => signedComparisonWeight n * ‖u n‖ ^ 2),
    sum_positive_core S hS h1 h2 h3 h4 (fun n => selectedOuterBaseline y n * ‖u n‖ ^ 2)]
  have hTail :
      (∑ n ∈ S.filter (fun n => 4 < n), signedComparisonWeight n * ‖u n‖ ^ 2) =
        ∑ n ∈ S.filter (fun n => 4 < n), selectedOuterBaseline y n * ‖u n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    have h := (Finset.mem_filter.mp hn).2
    have hp : (4 : ℝ) < n := by exact_mod_cast h
    simp [signedComparisonWeight, selectedOuterBaseline, show ¬ n ≤ 4 by omega,
      show n ≠ 1 by omega, abs_of_nonneg (show 0 ≤ axialMomentumReal n by
        unfold axialMomentumReal; linarith)]
  rw [hTail]
  have hp := firstOuterPair_gain (u 3) (u 1) _ (norm_phaseOnSide s y)
  have hq := secondOuterPair_gain (u 4) (u 2) _ (norm_phaseOnSide s y)
  norm_num [signedComparisonWeight, selectedOuterBaseline, axialMomentumReal,
    show signedWeightMilli 1 = 434 by decide +kernel, show signedWeightMilli 2 = 1391 by decide +kernel,
    show signedWeightMilli 3 = 250 by decide +kernel, show signedWeightMilli 4 = 350 by decide +kernel]
  linarith only [hp, hq]

end PeriodicAcoustic.Class62

