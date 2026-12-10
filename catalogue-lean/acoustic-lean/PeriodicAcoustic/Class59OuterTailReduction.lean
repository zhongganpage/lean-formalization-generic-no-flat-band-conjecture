import PeriodicAcoustic.Class59OuterSquareRetention

/-! The outer signed blocks retain their first three square outputs and
their exact retained diagonals. The remaining diagonal has the literal
positive tail weight. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class59

theorem signedBaseline_floor (y : Class43.TransverseCell) : (1/50 : ℝ) ≤ signedBaseline y := by
  have hchar (j : Fin 2) : ‖(fourier 1 (y j) : ℂ)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have h₁ := (Complex.abs_re_le_norm (fourier 1 (y 0))).trans_eq (hchar 0)
  have h₂ := Complex.abs_re_le_norm (fourier 1 (y 0)*fourier 1 (y 1))
  rw [norm_mul,hchar,hchar,one_mul] at h₂
  unfold signedBaseline axialCosineLoss diagonalCosineLoss
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]

private theorem complexSquareMultiply (x : ℝ) (z : ℂ) :
    conj z*(x : ℂ)*z = ((x*‖z‖^2 : ℝ) : ℂ) := by
  calc
    _ = (x : ℂ)*(z*conj z) := by ring
    _ = _ := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

/-- Exact retained outputs and the positive exterior baseline on either
of the two reflected outer blocks. -/
theorem signedOuterBlock_ge_retained_and_tail (s : Bool) (y : Class43.TransverseCell)
    (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (u : ℤ → ℂ) :
    (∑ n ∈ S, (if n ≤ 3 then 2*axialMomentumReal n*signedBaseline y
      else (1/25)*axialMomentumReal n)*‖u n‖^2) +
      (∑ a : Fin 3, ∑ o ∈ ({1,2,3} : Finset ℤ), outerSquareWeight a o y*
        ‖∑ n ∈ S, outerSquareRowValue a s y o n*u n‖^2) ≤
      (∑ n ∈ S, ∑ m ∈ S, conj (u n)*
        (signedMomentumFactor (outerLabel s n) (outerLabel s m)*
          Class37.axialSliceFourierCoeff Class49.alpha y (outerLabel s n-outerLabel s m))*u m).re := by
  let diag (n : ℤ) : ℝ := 2*axialMomentumReal n*signedBaseline y
  let diagTerm (n m : ℤ) : ℂ :=
    conj (u n)*(if n=m then (diag n:ℂ) else 0)*u m
  let sqTerm (a : Fin 3) (n m : ℤ) : ℂ := conj (u n)*outerSquareEntry a s n m y*u m
  have hEq :
      (∑ n ∈ S, ∑ m ∈ S, conj (u n)*
        (signedMomentumFactor (outerLabel s n) (outerLabel s m)*
          Class37.axialSliceFourierCoeff Class49.alpha y (outerLabel s n-outerLabel s m))*u m) =
        (∑ n ∈ S, diagTerm n n)+(∑ a, ∑ n ∈ S, ∑ m ∈ S, sqTerm a n m) := by
    calc
      _ = ∑ n ∈ S, ∑ m ∈ S, (diagTerm n m + ∑ a, sqTerm a n m) := by
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.sum_congr rfl
        intro m hm
        rw [signedOuterAxialEntry_eq s (hS n hn) (hS m hm)]
        simp only [diagTerm,diag,sqTerm,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro n hn
          apply Finset.sum_eq_single_of_mem n hn
          intro m _ hmn
          simp [diagTerm,Ne.symm hmn]
        · calc
            _ = ∑ n ∈ S, ∑ a, ∑ m ∈ S, sqTerm a n m :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = _ := Finset.sum_comm
  rw [hEq,Complex.add_re,Complex.re_sum,Complex.re_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro n hn
    simp only [diagTerm,ite_true,complexSquareMultiply,Complex.ofReal_re]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    split
    · exact le_rfl
    · have hp : 0 ≤ axialMomentumReal n := by
        have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS n hn
        unfold axialMomentumReal
        linarith
      dsimp only [diag]
      nlinarith only [mul_nonneg hp (sub_nonneg.mpr (signedBaseline_floor y))]
  · exact Finset.sum_le_sum (fun a _ => outerSquare_quadratic_ge_retained a s y S hS u)

end PeriodicAcoustic.Class59
