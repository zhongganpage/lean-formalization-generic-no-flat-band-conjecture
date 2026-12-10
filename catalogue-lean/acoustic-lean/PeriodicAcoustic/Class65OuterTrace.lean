import PeriodicAcoustic.Class65SecondJacobiForm

/-! Lower bounds on the two reflected outer axial halves. The two
first-harmonic output terms and the nonconstant baseline pay the
first-harmonic center-to-outer charge, leaving the full Jacobi traces. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class65

open Class59 Class62

/-- A common finite panel for the two parity chains, with heads 1 and 2. -/
def outerTracePanel (depth : ℕ) : Finset ℤ :=
  parityChain 1 (depth+1) ∪ parityChain 2 (depth+1)

theorem one_mem_outerTracePanel (depth : ℕ) : (1 : ℤ) ∈ outerTracePanel depth :=
  Finset.mem_union_left _ (parityChain_head _ _)

theorem two_mem_outerTracePanel (depth : ℕ) : (2 : ℤ) ∈ outerTracePanel depth :=
  Finset.mem_union_right _ (parityChain_head _ _)

theorem three_mem_outerTracePanel (depth : ℕ) : (3 : ℤ) ∈ outerTracePanel depth := by
  apply Finset.mem_union_left
  exact mem_parityChain.mpr ⟨1, by omega, by norm_num⟩

theorem four_mem_outerTracePanel (depth : ℕ) : (4 : ℤ) ∈ outerTracePanel depth := by
  apply Finset.mem_union_right
  exact mem_parityChain.mpr ⟨1, by omega, by norm_num⟩

theorem outerTracePanel_pos {depth : ℕ} {n : ℤ} (hn : n ∈ outerTracePanel depth) : 1 ≤ n := by
  rcases Finset.mem_union.mp hn with h | h <;>
    obtain ⟨j,_,he⟩ := mem_parityChain.mp h <;> omega

private theorem outerTracePanel_parities_disjoint (depth : ℕ) :
    Disjoint (parityChain 1 (depth+1)) (parityChain 2 (depth+1)) := by
  rw [Finset.disjoint_left]
  intro n hn hm
  obtain ⟨j,_,hj⟩ := mem_parityChain.mp hn
  obtain ⟨k,_,hk⟩ := mem_parityChain.mp hm
  omega

def secondOuterForm (s : Bool) (y : Class43.TransverseCell) (S : Finset ℤ) (u : ℤ → ℂ) : ℝ :=
  (∑ n ∈ S, ∑ m ∈ S, conj (u n)*secondAndBaselineEntry s y n m*u m).re

theorem secondOuterForm_eq_chains (s : Bool) (y : Class43.TransverseCell) (depth : ℕ)
    (u : ℤ → ℂ) :
    secondOuterForm s y (outerTracePanel depth) u =
      secondJacobiChainForm s y u 1 (depth+1)+secondJacobiChainForm s y u 2 (depth+1) := by
  let S := parityChain 1 (depth+1)
  let T := parityChain 2 (depth+1)
  let A (n m : ℤ) := conj (u n)*secondAndBaselineEntry s y n m*u m
  have hCross (n m : ℤ) (hn : n ∈ S) (hm : m ∈ T) : A n m = 0 ∧ A m n = 0 := by
    obtain ⟨i,_,hi⟩ := mem_parityChain.mp hn
    obtain ⟨j,_,hj⟩ := mem_parityChain.mp hm
    simp [A, secondAndBaselineEntry_zero s y (n := n) (m := m) (by omega) (by omega) (by omega),
      secondAndBaselineEntry_zero s y (n := m) (m := n) (by omega) (by omega) (by omega)]
  have hST : (∑ n ∈ S, ∑ m ∈ T, A n m) = 0 :=
    Finset.sum_eq_zero (fun n hn => Finset.sum_eq_zero (fun m hm => (hCross n m hn hm).1))
  have hTS : (∑ m ∈ T, ∑ n ∈ S, A m n) = 0 :=
    Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero (fun n hn => (hCross n m hn hm).2))
  change (∑ n ∈ S ∪ T, ∑ m ∈ S ∪ T, A n m).re =
    (∑ n ∈ S, ∑ m ∈ S, A n m).re+(∑ n ∈ T, ∑ m ∈ T, A n m).re
  have hD : Disjoint S T := outerTracePanel_parities_disjoint depth
  simp only [Finset.sum_union hD, Finset.sum_add_distrib,
    hST, hTS, add_zero, zero_add, Complex.add_re]

def outerSignedForm (s : Bool) (y : Class43.TransverseCell) (S : Finset ℤ) (u : ℤ → ℂ) : ℝ :=
  (∑ n ∈ S, ∑ m ∈ S, conj (u n)*fullSignedAxialEntry y (outerLabel s n) (outerLabel s m)*u m).re

private def residualWeight (y : Class43.TransverseCell) (n : ℤ) : ℝ :=
  2*axialMomentumReal n*((1/10)*axialCosineLoss y+(1/20)*diagonalCosineLoss y)

private theorem outerEntry_split (s : Bool) (y : Class43.TransverseCell) {n m : ℤ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    fullSignedAxialEntry y (outerLabel s n) (outerLabel s m) =
      secondAndBaselineEntry s y n m +
        (if n = m then (residualWeight y n : ℂ) else 0) +
        outerSquareEntry 1 s n m y + outerSquareEntry 2 s n m y := by
  rw [fullSignedAxialEntry, signedOuterAxialEntry_eq s hn hm, Fin.sum_univ_three, secondAndBaselineEntry]
  by_cases h : n = m
  · simp only [h, ite_true, residualWeight, signedBaseline]
    push_cast
    ring
  · simp only [h, ite_false, zero_add, add_zero]

private theorem diagonal_pair_re (a : ℝ) (z : ℂ) :
    (conj z*(a : ℂ)*z).re = a*‖z‖^2 := by
  calc
    _ = ((a : ℂ)*(z*conj z)).re := by congr 1; ring
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem outerSignedForm_split (s : Bool) (y : Class43.TransverseCell) (S : Finset ℤ)
    (hS : ∀ n ∈ S, 1 ≤ n) (u : ℤ → ℂ) :
    outerSignedForm s y S u = secondOuterForm s y S u +
      (∑ n ∈ S, residualWeight y n*‖u n‖^2) +
      (∑ n ∈ S, ∑ m ∈ S, conj (u n)*outerSquareEntry 1 s n m y*u m).re +
      (∑ n ∈ S, ∑ m ∈ S, conj (u n)*outerSquareEntry 2 s n m y*u m).re := by
  have hsum := Finset.sum_congr (s₁ := S) rfl (fun n hn =>
    Finset.sum_congr (s₁ := S) rfl (fun m hm => congrArg
      (fun c : ℂ => conj (u n)*c*u m) (outerEntry_split s y (hS n hn) (hS m hm))))
  unfold outerSignedForm secondOuterForm
  rw [hsum]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]
  have hd (n : ℤ) (hn : n ∈ S) :
      (∑ m ∈ S, conj (u n)*(if n = m then (residualWeight y n : ℂ) else 0)*u m) =
        conj (u n)*(residualWeight y n : ℂ)*u n := by
    rw [Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro m _ hm
      simp [Ne.symm hm]
  have hh : (∑ n ∈ S, ∑ m ∈ S, conj (u n)*(if n = m then (residualWeight y n : ℂ) else 0)*u m).re =
      ∑ n ∈ S, residualWeight y n*‖u n‖^2 := by
    rw [Finset.sum_congr rfl (fun n hn => hd n hn), Complex.re_sum]
    simp only [diagonal_pair_re]
  rw [hh]

theorem secondOuterForm_add_charge_le (s : Bool) (y : Class43.TransverseCell) (S : Finset ℤ)
    (hS : ∀ n ∈ S, 1 ≤ n) (h1 : (1 : ℤ) ∈ S) (u : ℤ → ℂ) :
    secondOuterForm s y S u+(4/5 : ℝ)*axialCosineLoss y*‖u 1‖^2 ≤ outerSignedForm s y S u := by
  have h0 : (0 : ℤ) ∉ S := fun h => (by norm_num : ¬ (1 : ℤ) ≤ 0) (hS 0 h)
  have hBase : residualWeight y 1*‖u 1‖^2 ≤ ∑ n ∈ S, residualWeight y n*‖u n‖^2 := by
    apply Finset.single_le_sum (f := fun n => residualWeight y n*‖u n‖^2) _ h1
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hS n hn
    have hp : 0 ≤ axialMomentumReal n := by unfold axialMomentumReal; linarith
    have hh := axialCosineLoss_nonneg y
    have hH := diagonalCosineLoss_nonneg y
    unfold residualWeight
    positivity
  have hB : (3/10 : ℝ)*axialCosineLoss y*‖u 1‖^2 ≤
      ∑ n ∈ S, residualWeight y n*‖u n‖^2 := by
    have hH := mul_nonneg (diagonalCosineLoss_nonneg y) (sq_nonneg ‖u 1‖)
    apply le_trans _ hBase
    norm_num [residualWeight, axialMomentumReal]
    linarith only [hH]
  have hp (j : ℤ) (hj : j ∈ ({1} : Finset ℤ)) : 1 ≤ j := by
    rw [Finset.mem_singleton.mp hj]
  have hA := outerSquare_quadratic_ge_outputs 1 s y S {1} hS hp u
  have hC := outerSquare_quadratic_ge_outputs 2 s y S {1} hS hp u
  have hOut₁ : (∑ o ∈ ({1} : Finset ℤ), outerSquareWeight 1 o y*
      ‖∑ n ∈ S, outerSquareRowValue 1 s y o n*u n‖^2) = (3/10)*axialCosineLoss y*‖u 1‖^2 := by
    norm_num [outerSquareRowSum_eq, outerSquareWeight, retainedSquareCoeff, retainedSquareDegree,
      axialMomentumReal, h0, h1]
    left
    ring
  have hOut₂ : (∑ o ∈ ({1} : Finset ℤ), outerSquareWeight 2 o y*
      ‖∑ n ∈ S, outerSquareRowValue 2 s y o n*u n‖^2) = (1/5)*axialCosineLoss y*‖u 1‖^2 := by
    norm_num [outerSquareRowSum_eq, outerSquareWeight, retainedSquareCoeff, retainedSquareDegree,
      axialMomentumReal, h0, h1, Matrix.cons_val_two]
    left
    ring
  rw [hOut₁] at hA
  rw [hOut₂] at hC
  rw [outerSignedForm_split s y S hS]
  linarith only [hB,hA,hC]

/-- The exact outer half trace estimate, after reserving the full C062
first-harmonic charge at row 1. -/
theorem outerSignedForm_ge_trace (p : DetuningRegime) (s : Bool) (y : Class43.TransverseCell)
    (depth : ℕ) (hDepth : p = .pointSix → 30 ≤ depth) (u : ℤ → ℂ) :
    3*‖u 1‖^2+5*‖u 2‖^2+((p.traceThreeMilli : ℝ)/1000)*‖u 3‖^2+
        ((p.traceFourMilli : ℝ)/1000)*‖u 4‖^2-
        2*((245/100)*‖u 1‖*‖u 3‖+(343/100)*‖u 2‖*‖u 4‖)+
        (4/5 : ℝ)*axialCosineLoss y*‖u 1‖^2 ≤ outerSignedForm s y (outerTracePanel depth) u := by
  refine le_trans ?_ (secondOuterForm_add_charge_le s y _ (fun _ => outerTracePanel_pos)
    (one_mem_outerTracePanel depth) u)
  rw [secondOuterForm_eq_chains, secondJacobiChainForm_succ, secondJacobiChainForm_succ]
  obtain ⟨h3,h4⟩ := secondJacobiChainForms_ge_trace p s y u depth hDepth
  have hP := (abs_le.mp (abs_secondJacobiPair_le s y u 1)).1
  have hQ := (abs_le.mp (abs_secondJacobiPair_le s y u 2)).1
  norm_num only [Int.reduceAdd] at hP hQ
  norm_num [axialMomentumReal, secondJacobiEdge]
  linarith only [h3,h4,hP,hQ]

end PeriodicAcoustic.Class65
