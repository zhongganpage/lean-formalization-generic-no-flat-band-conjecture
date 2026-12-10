import PeriodicAcoustic.Class62OuterSquareOutputs
import PeriodicAcoustic.Class63TailJacobiForms
import PeriodicAcoustic.Class65TraceComparison

/-! The full second-harmonic signed matrix, with its constant baseline,
has the exact two step-two Jacobi chains in Class 65. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class65

open Class59

def parityChain (n : ℤ) (depth : ℕ) : Finset ℤ :=
  (Finset.range (depth+1)).image (fun j : ℕ => n+2*(j : ℤ))

theorem mem_parityChain {n m : ℤ} {depth : ℕ} :
    m ∈ parityChain n depth ↔ ∃ j : ℕ, j ≤ depth ∧ n+2*(j : ℤ) = m := by
  simp only [parityChain, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

theorem parityChain_zero (n : ℤ) : parityChain n 0 = {n} := by
  simp [parityChain]

theorem parityChain_head (n : ℤ) (depth : ℕ) : n ∈ parityChain n depth :=
  mem_parityChain.mpr ⟨0, Nat.zero_le _, by simp⟩

theorem parityChain_succ (n : ℤ) (depth : ℕ) :
    parityChain n (depth+1) = insert n (parityChain (n+2) depth) := by
  ext m
  rw [mem_parityChain, Finset.mem_insert, mem_parityChain]
  constructor
  · rintro ⟨j,hj,he⟩
    cases j with
    | zero => exact Or.inl (by simpa [eq_comm] using he)
    | succ j => exact Or.inr ⟨j, by omega, by omega⟩
  · rintro (rfl | ⟨j,hj,he⟩)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨j+1, by omega, by omega⟩

theorem not_mem_parityChain_tail (n : ℤ) (depth : ℕ) : n ∉ parityChain (n+2) depth := by
  intro hm
  obtain ⟨j,_,he⟩ := mem_parityChain.mp hm
  omega

def secondJacobiEdge (n : ℤ) : ℝ := (49/100)*(2*(n : ℝ)+3)

def secondAndBaselineEntry (s : Bool) (y : Class43.TransverseCell) (n m : ℤ) : ℂ :=
  (if n = m then (((1/25 : ℝ)*axialMomentumReal n : ℝ) : ℂ) else 0) +
    outerSquareEntry 0 s n m y

theorem secondAndBaselineEntry_diag (s : Bool) (y : Class43.TransverseCell) (n : ℤ) :
    secondAndBaselineEntry s y n n = (2*axialMomentumReal n : ℝ) := by
  norm_num [secondAndBaselineEntry, outerSquareEntry, outerSquareWeight, retainedSquareCoeff,
    retainedSquareDegree, axialMomentumReal]
  ring

theorem secondAndBaselineEntry_lower (s : Bool) (y : Class43.TransverseCell) (n : ℤ) :
    secondAndBaselineEntry s y (n+2) n =
      (secondJacobiEdge n : ℂ)*retainedSquarePhaseOnSide 0 s y := by
  have hn : n+2 ≠ n := by omega
  have hd : n+2-n = (2 : ℤ) := by omega
  simp only [secondAndBaselineEntry, hn, ite_false, outerSquareEntry, hd,
    show retainedSquareDegree 0 = 2 by rfl, Nat.cast_ofNat, ite_true, zero_add]
  congr 1
  norm_num [outerSquareWeight, retainedSquareCoeff, retainedSquareDegree,
    axialMomentumReal, secondJacobiEdge]
  ring

theorem secondAndBaselineEntry_upper (s : Bool) (y : Class43.TransverseCell) (n : ℤ) :
    secondAndBaselineEntry s y n (n+2) =
      (secondJacobiEdge n : ℂ)*conj (retainedSquarePhaseOnSide 0 s y) := by
  have hn : n ≠ n+2 := by omega
  have hd : n-(n+2) = (-2 : ℤ) := by omega
  simp only [secondAndBaselineEntry, hn, ite_false, outerSquareEntry, hd,
    show retainedSquareDegree 0 = 2 by rfl, Nat.cast_ofNat, show (-2 : ℤ) ≠ 2 by decide,
    ite_true, zero_add]
  congr 1
  norm_num [outerSquareWeight, retainedSquareCoeff, retainedSquareDegree,
    axialMomentumReal, secondJacobiEdge]
  ring

theorem secondAndBaselineEntry_zero (s : Bool) (y : Class43.TransverseCell) {n m : ℤ}
    (he : n ≠ m) (h₁ : n-m ≠ 2) (h₂ : n-m ≠ -2) :
    secondAndBaselineEntry s y n m = 0 := by
  simp [secondAndBaselineEntry, outerSquareEntry, he, h₁, h₂, retainedSquareDegree]

/-- Finite quadratic pairing on one parity chain, including the original
diagonal at both boundaries. -/
def secondJacobiChainForm (s : Bool) (y : Class43.TransverseCell)
    (u : ℤ → ℂ) (n : ℤ) (depth : ℕ) : ℝ :=
  (∑ r ∈ parityChain n depth, ∑ m ∈ parityChain n depth,
    conj (u r)*secondAndBaselineEntry s y r m*u m).re

def secondJacobiPair (s : Bool) (y : Class43.TransverseCell) (u : ℤ → ℂ) (n : ℤ) : ℝ :=
  (conj (u (n+2))*retainedSquarePhaseOnSide 0 s y*u n).re

theorem abs_secondJacobiPair_le (s : Bool) (y : Class43.TransverseCell) (u : ℤ → ℂ) (n : ℤ) :
    |secondJacobiPair s y u n| ≤ ‖u n‖*‖u (n+2)‖ := by
  have hp : ‖retainedSquarePhaseOnSide 0 s y‖ = 1 := by
    cases s <;> simp [retainedSquarePhaseOnSide, retainedSquarePhase]
  unfold secondJacobiPair
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, hp, mul_one, mul_comm]

private theorem diagonal_pair_re (a : ℝ) (z : ℂ) :
    (conj z*(a : ℂ)*z).re = a*‖z‖^2 := by
  calc
    _ = ((a : ℂ)*(z*conj z)).re := by congr 1; ring
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem secondJacobiChainForm_zero (s : Bool) (y : Class43.TransverseCell) (u : ℤ → ℂ) (n : ℤ) :
    secondJacobiChainForm s y u n 0 = 2*axialMomentumReal n*‖u n‖^2 := by
  rw [secondJacobiChainForm, parityChain_zero, Finset.sum_singleton, Finset.sum_singleton,
    secondAndBaselineEntry_diag, diagonal_pair_re]

theorem secondJacobiChainForm_succ (s : Bool) (y : Class43.TransverseCell) (u : ℤ → ℂ)
    (n : ℤ) (depth : ℕ) :
    secondJacobiChainForm s y u n (depth+1) =
      2*axialMomentumReal n*‖u n‖^2+
        2*secondJacobiEdge n*secondJacobiPair s y u n+
        secondJacobiChainForm s y u (n+2) depth := by
  let S := parityChain (n+2) depth
  let T (j k : ℤ) := conj (u j)*secondAndBaselineEntry s y j k*u k
  have hHead : n+2 ∈ S := parityChain_head _ _
  have hNot : n ∉ S := not_mem_parityChain_tail _ _
  have hUpper : (∑ m ∈ S, T n m) = T n (n+2) := by
    apply Finset.sum_eq_single_of_mem _ hHead
    intro m hm hn
    obtain ⟨j,_,he⟩ := mem_parityChain.mp hm
    simp [T, secondAndBaselineEntry_zero s y (n := n) (m := m)
      (by omega) (by omega) (by omega)]
  have hLower : (∑ m ∈ S, T m n) = T (n+2) n := by
    apply Finset.sum_eq_single_of_mem _ hHead
    intro m hm hn
    obtain ⟨j,_,he⟩ := mem_parityChain.mp hm
    simp [T, secondAndBaselineEntry_zero s y (n := m) (m := n)
      (by omega) (by omega) (by omega)]
  have hsum : (∑ j ∈ insert n S, ∑ m ∈ insert n S, T j m) =
      T n n+T n (n+2)+T (n+2) n+∑ j ∈ S, ∑ m ∈ S, T j m := by
    rw [Finset.sum_insert hNot]
    simp only [Finset.sum_insert hNot, Finset.sum_add_distrib, hUpper, hLower]
    ring
  have hPair : (T n (n+2)+T (n+2) n).re =
      2*secondJacobiEdge n*secondJacobiPair s y u n := by
    have hc : T n (n+2) = conj (T (n+2) n) := by
      simp only [T, secondAndBaselineEntry_lower, secondAndBaselineEntry_upper, map_mul,
        Complex.conj_conj, Complex.conj_ofReal]
      ring
    rw [hc, Complex.add_re, Complex.conj_re]
    have hl : (T (n+2) n).re = secondJacobiEdge n*secondJacobiPair s y u n := by
      simp only [T, secondAndBaselineEntry_lower, secondJacobiPair]
      rw [show conj (u (n+2))*((secondJacobiEdge n : ℂ)*retainedSquarePhaseOnSide 0 s y)*u n =
        (secondJacobiEdge n : ℂ)*(conj (u (n+2))*retainedSquarePhaseOnSide 0 s y*u n) by ring]
      simp
    rw [hl]
    ring
  have hdiag : (T n n).re = 2*axialMomentumReal n*‖u n‖^2 := by
    simp only [T, secondAndBaselineEntry_diag, diagonal_pair_re]
  unfold secondJacobiChainForm
  rw [parityChain_succ]
  change (∑ j ∈ insert n S, ∑ m ∈ insert n S, T j m).re = _+_+(∑ j ∈ S, ∑ m ∈ S, T j m).re
  rw [hsum, show T n n+T n (n+2)+T (n+2) n = T n n+(T n (n+2)+T (n+2) n) by ring,
    Complex.add_re, Complex.add_re, hdiag, hPair]

/-- The exact finite Class 65 form is twice the Class 63 Jacobi form
with the original physical row sequence and its character phases. -/
theorem secondJacobiChainForm_eq_tailJacobiForm (s : Bool) (y : Class43.TransverseCell) (u : ℤ → ℂ)
    (n : ℤ) (depth : ℕ) :
    secondJacobiChainForm s y u n depth =
      2*Class63.tailJacobiForm (axialMomentumReal n/2) (fun k => u (n+2*(k : ℤ)))
        (fun k => secondJacobiPair s y u (n+2*(k : ℤ))) depth := by
  induction depth generalizing n with
  | zero =>
    rw [secondJacobiChainForm_zero, Class63.tailJacobiForm]
    push_cast
    simp
    ring
  | succ k ih =>
    rw [secondJacobiChainForm_succ, ih (n+2), Class63.tailJacobiForm]
    have hshift (j : ℕ) : n+2*((j+1 : ℕ) : ℤ) = n+2+2*(j : ℤ) := by omega
    simp only [hshift, Nat.cast_zero, mul_zero, add_zero]
    rw [show axialMomentumReal n/2+1 = axialMomentumReal (n+2)/2 by
      unfold axialMomentumReal; push_cast; ring]
    unfold secondJacobiEdge Class63.tailJacobiEdge axialMomentumReal
    ring

theorem secondJacobiChainForm_ge_pivot (s : Bool) (y : Class43.TransverseCell) (u : ℤ → ℂ)
    (n depth : ℕ) (hn : 3 ≤ n) :
    dividedJacobiPivot n depth*‖u n‖^2 ≤ secondJacobiChainForm s y u n depth := by
  rw [secondJacobiChainForm_eq_tailJacobiForm, dividedJacobiPivot]
  have hnp : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (5/4 : ℝ) ≤ axialMomentumReal (n : ℤ)/2 := by
    unfold axialMomentumReal
    push_cast
    linarith
  have hpair : ∀ k : ℕ, |secondJacobiPair s y u ((n : ℤ)+2*(k : ℤ))| ≤
      ‖u ((n : ℤ)+2*(k : ℤ))‖*‖u ((n : ℤ)+2*((k+1 : ℕ) : ℤ))‖ := by
    intro k
    rw [show (n : ℤ)+2*((k+1 : ℕ) : ℤ) = (n : ℤ)+2*(k : ℤ)+2 by omega]
    exact abs_secondJacobiPair_le s y u _
  have h := Class63.tailJacobiForm_ge_pivot depth _ hx _ _ hpair
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [axialMomentumReal, Int.cast_natCast, Nat.cast_zero, mul_zero, add_zero, mul_assoc] using hh

theorem secondJacobiChainForms_ge_trace (p : DetuningRegime) (s : Bool) (y : Class43.TransverseCell)
    (u : ℤ → ℂ) (depth : ℕ) (hDepth : p = .pointSix → 30 ≤ depth) :
    ((p.traceThreeMilli : ℝ)/1000)*‖u 3‖^2 ≤ secondJacobiChainForm s y u 3 depth ∧
      ((p.traceFourMilli : ℝ)/1000)*‖u 4‖^2 ≤ secondJacobiChainForm s y u 4 depth := by
  obtain ⟨h₃,h₄⟩ := p.trace_bounds depth hDepth
  exact ⟨(mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans
      (secondJacobiChainForm_ge_pivot s y u 3 depth (by decide)),
    (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)).trans
      (secondJacobiChainForm_ge_pivot s y u 4 depth (by decide))⟩

end PeriodicAcoustic.Class65
