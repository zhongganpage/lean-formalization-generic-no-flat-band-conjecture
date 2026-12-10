import PeriodicAcoustic.Class59SignedComparison
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! In the real form of a Hermitian matrix tested against a diagonal
sign, only couplings between equal signs survive. A real symmetric
row cap therefore gives the exterior signed coercivity from the source. -/

noncomputable section

open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class65

variable {ι : Type*}

private def pairCoeff (V : Matrix ι ι ℂ) (x : ι → ℂ) (i j : ι) : ℂ :=
  conj (x i)*V i j*x j

private theorem pairCoeff_re_swap (V : Matrix ι ι ℂ) (hV : V.IsHermitian) (x : ι → ℂ)
    (i j : ι) : (pairCoeff V x j i).re = (pairCoeff V x i j).re := by
  have h : conj (pairCoeff V x j i) = pairCoeff V x i j := by
    have hEntry : conj (V j i) = V i j := hV.apply i j
    simp only [pairCoeff,map_mul,Complex.conj_conj,hEntry]
    ring
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re h)

private theorem pairCoeff_re_diagonal (V : Matrix ι ι ℂ) (x : ι → ℂ) (i : ι) :
    (pairCoeff V x i i).re = (V i i).re*‖x i‖^2 := by
  have h : pairCoeff V x i i = V i i*(conj (x i)*x i) := by
    unfold pairCoeff
    ring
  rw [h,← Complex.normSq_eq_conj_mul_self,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.normSq_eq_norm_sq]

private theorem pairCoeff_abs_re_le (V : Matrix ι ι ℂ) (x : ι → ℂ) (i j : ι) :
    |(pairCoeff V x i j).re| ≤ ‖V i j‖*‖x i‖*‖x j‖ := by
  calc
    _ ≤ ‖pairCoeff V x i j‖ := Complex.abs_re_le_norm _
    _ = _ := by simp only [pairCoeff,norm_mul,Complex.norm_conj]; ring

variable [Fintype ι]

def finiteSignedQuadratic (V : Matrix ι ι ℂ) (s : ι → ℝ) (x : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, s i*(pairCoeff V x i j).re

theorem finiteSignedQuadratic_eq_averaged (V : Matrix ι ι ℂ) (hV : V.IsHermitian)
    (s : ι → ℝ) (x : ι → ℂ) :
    finiteSignedQuadratic V s x =
      ∑ i, ∑ j, ((s i+s j)/2)*(pairCoeff V x i j).re := by
  have hSwap : (∑ i, ∑ j, s j*(pairCoeff V x i j).re) = finiteSignedQuadratic V s x := by
    rw [Finset.sum_comm]
    simp only [finiteSignedQuadratic,pairCoeff_re_swap V hV x]
  unfold finiteSignedQuadratic at hSwap ⊢
  simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,hSwap]
  ring

section Decidable

variable [DecidableEq ι]

def sameSignOffdiag (s : ι → ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i ≠ j ∧ s i = s j then C i j else 0

/-- Signed exterior row coercivity in the finite Laurent section. The
input caps may be rounded rationals greater than the exact moduli. -/
theorem finiteSignedQuadratic_ge_of_rows (V : Matrix ι ι ℂ) (hV : V.IsHermitian)
    (s : ι → ℝ) (hS : ∀ i, s i = 1 ∨ s i = -1)
    (C : Matrix ι ι ℝ) (hC : ∀ i j, 0 ≤ C i j) (hSym : ∀ i j, C i j = C j i)
    (hNorm : ∀ i j, i ≠ j → s i = s j → ‖V i j‖ ≤ C i j) (x : ι → ℂ) :
    ∑ i, (s i*(V i i).re-∑ j, sameSignOffdiag s C i j)*‖x i‖^2 ≤
      finiteSignedQuadratic V s x := by
  let T := sameSignOffdiag s C
  have hT : ∀ i j, 0 ≤ T i j := by
    intro i j
    unfold T sameSignOffdiag
    split
    · exact hC i j
    · exact le_rfl
  have hTSym : ∀ i j, T i j = T j i := by
    intro i j
    unfold T sameSignOffdiag
    rw [hSym i j]
    simp only [ne_comm,eq_comm]
  have hBound := Class59.weighted_row_upper T hT hTSym (fun _ => 1) (fun i => ‖x i‖)
    (fun _ => zero_lt_one)
  simp only [mul_one,div_one] at hBound
  have hEntry (i j : ι) :
      (if i = j then s i*(V i i).re*‖x i‖^2 else 0) - T i j*‖x i‖*‖x j‖ ≤
        ((s i+s j)/2)*(pairCoeff V x i j).re := by
    by_cases hEq : i = j
    · subst j
      have h : (s i+s i)/2 = s i := by ring
      simp [T,sameSignOffdiag,pairCoeff_re_diagonal,h,mul_assoc]
    · have hPair := pairCoeff_abs_re_le V x i j
      by_cases hSame : s i = s j
      · have hCap := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hNorm i j hEq hSame) (norm_nonneg (x i))) (norm_nonneg (x j))
        have hAbs := abs_le.mp (hPair.trans hCap)
        simp only [T,sameSignOffdiag, hEq,hSame,ne_eq,not_false_eq_true,true_and,ite_true,ite_false,zero_sub]
        rcases hS j with hs|hs <;> rw [hs] <;> norm_num <;> linarith only [hAbs]
      · have hOpp : s i+s j = 0 := by
          rcases hS i with hi|hi <;> rcases hS j with hj|hj <;> simp_all
        simp [T,sameSignOffdiag,hEq,hSame,hOpp]
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hEntry i j))
  have hDiag (i : ι) :
      (∑ j : ι, if i = j then s i*(V i i).re*‖x i‖^2 else 0) =
        s i*(V i i).re*‖x i‖^2 := by
    simp
  simp only [Finset.sum_sub_distrib,hDiag] at hSum
  rw [← finiteSignedQuadratic_eq_averaged V hV s x] at hSum
  simp only [sub_mul,Finset.sum_sub_distrib]
  linarith only [hBound,hSum]

end Decidable
end PeriodicAcoustic.Class65
