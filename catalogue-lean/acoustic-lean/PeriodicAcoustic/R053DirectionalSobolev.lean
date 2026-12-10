import PeriodicAcoustic.R053DirectionalFourier

/-! The shifted directional symbol has exactly one Sobolev order, with no frequency-separation assumption. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Remark053

def directionWeight {d : Type*} [Fintype d] (ω : d → ℝ) (n : d → ℤ) : ℝ :=
  1 + (directionFrequency ω n)^2

theorem shiftedSymbol_sq_norm {d : Type*} [Fintype d] (ω : d → ℝ)
    (p τ : ℝ) (n : d → ℤ) :
    ‖shiftedSymbol ω p τ n‖^2 = (directionFrequency ω n+p)^2+τ^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [shiftedSymbol,Complex.mul_re,Complex.mul_im,pow_two]

theorem directional_symbol_weight_bounds {d : Type*} [Fintype d] (ω : d → ℝ)
    (p τ : ℝ) (hτ : τ ≠ 0) (n : d → ℤ) :
    ‖shiftedSymbol ω p τ n‖^2 ≤ (2+2*p^2+τ^2)*directionWeight ω n ∧
    directionWeight ω n ≤ (2+(1+2*p^2)/τ^2)*‖shiftedSymbol ω p τ n‖^2 := by
  let q := directionFrequency ω n
  rw [shiftedSymbol_sq_norm]
  change (q+p)^2+τ^2 ≤ (2+2*p^2+τ^2)*(1+q^2) ∧
    1+q^2 ≤ (2+(1+2*p^2)/τ^2)*((q+p)^2+τ^2)
  constructor
  · have hq : (q+p)^2 ≤ 2*q^2+2*p^2 := by nlinarith only [sq_nonneg (q-p)]
    nlinarith only [hq,mul_nonneg (sq_nonneg p) (sq_nonneg q),
      mul_nonneg (sq_nonneg τ) (sq_nonneg q)]
  · have ht := sq_pos_of_ne_zero hτ
    have he := div_mul_cancel₀ (1+2*p^2) ht.ne'
    have horig : q^2 ≤ 2*(q+p)^2+2*p^2 := by nlinarith only [sq_nonneg (q+2*p)]
    have hnonneg : 0 ≤ ((1+2*p^2)/τ^2)*((q+p)^2) := by positivity
    nlinarith only [he,horig,hnonneg,sq_nonneg τ]

/-- Multiplication by the shifted symbol trades exactly one directional
Sobolev order, including the distributional order minus one. -/
theorem summable_shifted_directional_iff {d : Type*} [Fintype d]
    (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0) (s : ℤ) (c : (d → ℤ) → ℂ) :
    (Summable fun n => directionWeight ω n ^ s * ‖shiftedSymbol ω p τ n*c n‖^2) ↔
    (Summable fun n => directionWeight ω n ^ (s+1) * ‖c n‖^2) := by
  have hpos (n : d → ℤ) : 0 < directionWeight ω n := by unfold directionWeight; positivity
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (zpow_nonneg (hpos n).le _) (sq_nonneg _)) ?_
      (h.mul_left (2+(1+2*p^2)/τ^2))
    intro n
    have hw := (directional_symbol_weight_bounds ω p τ hτ n).2
    have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw (sq_nonneg ‖c n‖)) (zpow_nonneg (hpos n).le s)
    rw [zpow_add₀ (hpos n).ne',zpow_one,norm_mul,mul_pow]
    calc
      _ = directionWeight ω n ^ s * (directionWeight ω n * ‖c n‖^2) := by ring
      _ ≤ directionWeight ω n ^ s * (((2+(1+2*p^2)/τ^2)*‖shiftedSymbol ω p τ n‖^2) * ‖c n‖^2) := hb
      _ = _ := by ring
  · intro h
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (zpow_nonneg (hpos n).le _) (sq_nonneg _)) ?_
      (h.mul_left (2+2*p^2+τ^2))
    intro n
    have hw := (directional_symbol_weight_bounds ω p τ hτ n).1
    have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw (sq_nonneg ‖c n‖)) (zpow_nonneg (hpos n).le s)
    rw [zpow_add₀ (hpos n).ne',zpow_one,norm_mul,mul_pow]
    calc
      _ = directionWeight ω n ^ s * (‖shiftedSymbol ω p τ n‖^2 * ‖c n‖^2) := by ring
      _ ≤ directionWeight ω n ^ s * (((2+2*p^2+τ^2)*directionWeight ω n)*‖c n‖^2) := hb
      _ = _ := by ring


end PeriodicAcoustic.Remark053
