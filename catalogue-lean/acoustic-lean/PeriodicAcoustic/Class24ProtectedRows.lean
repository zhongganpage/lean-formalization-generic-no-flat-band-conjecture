import PeriodicAcoustic.Class20BoundedFourierArray

/-! A block with separated momentum rows and columns is exponentially
small at the rate supplied by its actual weighted Fourier array. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class24

open Class20

variable {Γ E : Type*} [NormedAddCommGroup Γ] [NormedAddCommGroup E]

open scoped Classical in
def protectedFourierCoefficient
    (rows cols : Set Γ) (A : Γ → Γ → ℂ) (n g : Γ) : ℂ :=
  if n ∈ rows ∧ n-g ∈ cols then A n g else 0

theorem exists_protectedFourierArray_of_shift_separation
    (rows cols : Set Γ) (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    (hM : ∀ g, 0 ≤ M g) (hA : ∀ n g, ‖A n g‖ ≤ M g)
    (w a : ℝ) (hw : 0 ≤ w)
    (hApart : ∀ n g, n ∈ rows → n-g ∈ cols → a ≤ ‖g‖)
    (hSum : Summable (fun g => Real.exp (w*‖g‖)*M g)) :
    ∃ Q : FourierCoefficients Γ →L[ℂ] FourierCoefficients Γ,
      (∀ u n, Q u n = ∑' g, protectedFourierCoefficient rows cols A n g*u (n-g)) ∧
      ‖Q‖ ≤ Real.exp (-w*a)*(∑' g, Real.exp (w*‖g‖)*M g) := by
  classical
  let W (g : Γ) := Real.exp (-w*a)*(Real.exp (w*‖g‖)*M g)
  have hW (g : Γ) : 0 ≤ W g :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hM g))
  have hCoeff (n g : Γ) : ‖protectedFourierCoefficient rows cols A n g‖ ≤ W g := by
    unfold protectedFourierCoefficient
    split
    · rename_i h
      refine (hA n g).trans ?_
      have hExp : 1 ≤ Real.exp (-w*a)*Real.exp (w*‖g‖) := by
        rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
        have h := mul_le_mul_of_nonneg_left (hApart n g h.1 h.2) hw
        linarith only [h]
      change M g ≤ Real.exp (-w*a)*(Real.exp (w*‖g‖)*M g)
      rw [← mul_assoc]
      exact (one_mul (M g)).symm.le.trans (mul_le_mul_of_nonneg_right hExp (hM g))
    · simpa only [norm_zero] using hW g
  have hS : Summable W := hSum.mul_left _
  let Q : FourierCoefficients Γ →L[ℂ] FourierCoefficients Γ :=
    ∑' g, boundedFourierShift g (fun n => protectedFourierCoefficient rows cols A n g)
      (W g) (hW g) (fun n => hCoeff n g)
  refine ⟨Q,fun u n => fourierShiftArray_apply _ W hW hCoeff hS u n,?_⟩
  have hNorm := (summable_fourierShiftArray _ W hW hCoeff hS).2
  simpa only [Q,W,tsum_mul_left] using hNorm

theorem exists_protectedFourierArray_of_momentum_separation
    (rows cols : Set Γ) (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    (hM : ∀ g, 0 ≤ M g) (hA : ∀ n g, ‖A n g‖ ≤ M g)
    (w a C h : ℝ) (hw : 0 ≤ w) (hC : 0 < C) (hh : 0 < h)
    (P : Γ → E)
    (hLipschitz : ∀ n g, ‖P n-P (n-g)‖ ≤ C*h*‖g‖)
    (hApart : ∀ n g, n ∈ rows → n-g ∈ cols → a ≤ ‖P n-P (n-g)‖)
    (hSum : Summable (fun g => Real.exp (w*‖g‖)*M g)) :
    ∃ Q : FourierCoefficients Γ →L[ℂ] FourierCoefficients Γ,
      (∀ u n, Q u n = ∑' g, protectedFourierCoefficient rows cols A n g*u (n-g)) ∧
      ‖Q‖ ≤ Real.exp (-(w*a)/(C*h))*(∑' g, Real.exp (w*‖g‖)*M g) := by
  have hSep (n g : Γ) (hn : n ∈ rows) (hg : n-g ∈ cols) : a/(C*h) ≤ ‖g‖ :=
    (div_le_iff₀ (mul_pos hC hh)).mpr
      ((hApart n g hn hg).trans (by simpa only [mul_comm ‖g‖] using hLipschitz n g))
  obtain ⟨Q,hQ,hNorm⟩ := exists_protectedFourierArray_of_shift_separation rows cols A M hM hA
    w (a/(C*h)) hw hSep hSum
  refine ⟨Q,hQ,hNorm.trans_eq ?_⟩
  congr 1
  congr 1
  ring

end PeriodicAcoustic.Class24
