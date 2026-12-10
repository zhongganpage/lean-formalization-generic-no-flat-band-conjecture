import PeriodicAcoustic.Class59OuterTailReduction
import PeriodicAcoustic.Class62RemovedCenterEntries

/-! Keep the first output of each first-harmonic square and the first
four outputs of the dominant second-harmonic square. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59

def selectedOuterOutputs (a : Fin 3) : Finset ℤ :=
  if a = 0 then {1,2,3,4} else {1}

def selectedOuterBaseline (y : Class43.TransverseCell) (n : ℤ) : ℝ :=
  (1/25) * axialMomentumReal n + if n = 1 then (3/10) * axialCosineLoss y else 0

private theorem outerSquareWeight_nonneg (a : Fin 3) {o : ℤ} (ho : 1 ≤ o)
    (y : Class43.TransverseCell) : 0 ≤ outerSquareWeight a o y := by
  have hh := axialCosineLoss_nonneg y
  have hc : 0 ≤ retainedSquareCoeff a y := by
    fin_cases a <;> simp [retainedSquareCoeff] <;> positivity
  have hdeg : (retainedSquareDegree a : ℝ) ≤ 2 := by
    fin_cases a <;> norm_num [retainedSquareDegree]
  have ho' : (1 : ℝ) ≤ o := by exact_mod_cast ho
  unfold outerSquareWeight axialMomentumReal
  exact mul_nonneg (mul_nonneg (by norm_num) hc) (by linarith)

theorem outerSquare_quadratic_ge_outputs (a : Fin 3) (s : Bool) (y : Class43.TransverseCell)
    (S F : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (hF : ∀ n ∈ F, 1 ≤ n) (u : ℤ → ℂ) :
    (∑ o ∈ F, outerSquareWeight a o y *
      ‖∑ n ∈ S, outerSquareRowValue a s y o n * u n‖ ^ 2) ≤
      (∑ n ∈ S, ∑ m ∈ S, conj (u n) * outerSquareEntry a s n m y * u m).re := by
  let R := (S ∪ S.image (fun n => n + (retainedSquareDegree a : ℤ))) ∪ F
  have hR (o : ℤ) (ho : o ∈ R) : 1 ≤ o := by
    rcases Finset.mem_union.mp ho with ho | ho
    · rcases Finset.mem_union.mp ho with hn | hi
      · exact hS o hn
      · obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
        have h := hS n hn
        omega
    · exact hF o ho
  rw [outerSquare_quadratic_eq_gram a s y S R
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (fun n hn => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))),
    Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg (show F ⊆ R from Finset.subset_union_right)
  intro o ho _
  exact mul_nonneg (outerSquareWeight_nonneg a (hR o ho) y) (sq_nonneg _)

private theorem baseline_lower (y : Class43.TransverseCell) (n : ℤ) (hn : 1 ≤ n) :
    selectedOuterBaseline y n ≤ 2 * axialMomentumReal n * signedBaseline y := by
  have hh := axialCosineLoss_nonneg y
  have hH := diagonalCosineLoss_nonneg y
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ axialMomentumReal n := by unfold axialMomentumReal; linarith
  by_cases h : n = 1
  · subst n
    simp only [selectedOuterBaseline, ite_true]
    norm_num [axialMomentumReal, signedBaseline]
    linarith only [hH]
  · simp only [selectedOuterBaseline, h, ite_false, add_zero, signedBaseline]
    have ht := mul_nonneg hp (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/10) hh)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/20) hH))
    linarith only [ht]

private theorem diagonal_outer_re (z : ℂ) (a : ℝ) :
    (conj z * (a : ℂ) * z).re = a * ‖z‖ ^ 2 := by
  calc
    _ = ((a : ℂ) * (z * conj z)).re := by congr 1; ring
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem outerSigned_ge_selected (s : Bool) (y : Class43.TransverseCell) (S : Finset ℤ)
    (hS : ∀ n ∈ S, 1 ≤ n) (u : ℤ → ℂ) :
    (∑ n ∈ S, selectedOuterBaseline y n * ‖u n‖ ^ 2) +
      (∑ a : Fin 3, ∑ o ∈ selectedOuterOutputs a, outerSquareWeight a o y *
        ‖∑ n ∈ S, outerSquareRowValue a s y o n * u n‖ ^ 2) ≤
      (∑ n ∈ S, ∑ m ∈ S, conj (u n) * fullSignedAxialEntry y (outerLabel s n)
        (outerLabel s m) * u m).re := by
  let diag (n : ℤ) : ℝ := 2 * axialMomentumReal n * signedBaseline y
  let diagTerm (n m : ℤ) : ℂ := conj (u n) * (if n=m then (diag n : ℂ) else 0) * u m
  let sqTerm (a : Fin 3) (n m : ℤ) : ℂ := conj (u n) * outerSquareEntry a s n m y * u m
  have hEq :
      (∑ n ∈ S, ∑ m ∈ S, conj (u n) * fullSignedAxialEntry y (outerLabel s n)
        (outerLabel s m) * u m) =
        (∑ n ∈ S, diagTerm n n) + (∑ a, ∑ n ∈ S, ∑ m ∈ S, sqTerm a n m) := by
    calc
      _ = ∑ n ∈ S, ∑ m ∈ S, (diagTerm n m + ∑ a, sqTerm a n m) := by
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.sum_congr rfl
        intro m hm
        rw [fullSignedAxialEntry, signedOuterAxialEntry_eq s (hS n hn) (hS m hm)]
        simp only [diagTerm, diag, sqTerm, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro n hn
          apply Finset.sum_eq_single_of_mem n hn
          intro m _ hmn
          simp [diagTerm, Ne.symm hmn]
        · calc
            _ = ∑ n ∈ S, ∑ a, ∑ m ∈ S, sqTerm a n m :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = _ := Finset.sum_comm
  rw [hEq, Complex.add_re, Complex.re_sum, Complex.re_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro n hn
    simp only [diagTerm, ite_true, diagonal_outer_re]
    exact mul_le_mul_of_nonneg_right (baseline_lower y n (hS n hn)) (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro a _
    apply outerSquare_quadratic_ge_outputs a s y S (selectedOuterOutputs a) hS _ u
    intro o ho
    by_cases ha : a = 0
    · simp [selectedOuterOutputs, ha] at ho
      omega
    · simp [selectedOuterOutputs, ha] at ho
      omega

theorem outerSquareRowSum_eq (a : Fin 3) (s : Bool) (y : Class43.TransverseCell)
    (S : Finset ℤ) (o : ℤ) (u : ℤ → ℂ) :
    (∑ n ∈ S, outerSquareRowValue a s y o n * u n) =
      (if o ∈ S then u o else 0) +
        if o - (retainedSquareDegree a : ℤ) ∈ S then
          retainedSquarePhaseOnSide a s y * u (o - (retainedSquareDegree a : ℤ)) else 0 := by
  simp only [outerSquareRowValue, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  have h (n : ℤ) : o = n + (retainedSquareDegree a : ℤ) ↔
      n = o - (retainedSquareDegree a : ℤ) := by omega
  simp only [h, Finset.sum_ite_eq, Finset.sum_ite_eq']

end PeriodicAcoustic.Class62

