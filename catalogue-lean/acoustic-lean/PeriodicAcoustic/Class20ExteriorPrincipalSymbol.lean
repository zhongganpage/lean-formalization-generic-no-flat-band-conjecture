import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt

/-! The real off-oval optical gap gives an order-two elliptic
lower bound for the exterior principal symbol. -/

noncomputable section

namespace PeriodicAcoustic.Class20

/-- Exterior principal symbol of the conjugated reference channel. -/
def exteriorPrincipalSymbol (η A v : ℝ) : ℂ :=
  ((η : ℂ)+(A : ℂ)*Complex.I)^2+(v : ℂ)^2

theorem exteriorPrincipalSymbol_factorization (η A v : ℝ) :
    exteriorPrincipalSymbol η A v =
      ((η : ℂ)+((A+v : ℝ) : ℂ)*Complex.I)*
        ((η : ℂ)+((A-v : ℝ) : ℂ)*Complex.I) := by
  unfold exteriorPrincipalSymbol
  push_cast
  linear_combination (v : ℂ)^2 * Complex.I_sq

/-- With positive optical slope sum and a signed-gap magnitude,
the exterior symbol controls both axial and transverse momentum. -/
theorem norm_exteriorPrincipalSymbol_ge (η A v ν : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hν : 0 ≤ ν)
    (hPlus : δ*(1+ν) ≤ A+v) (hMinus : δ*(1+ν) ≤ |A-v|) :
    δ^2*(1+η^2+ν^2) ≤ ‖exteriorPrincipalSymbol η A v‖ := by
  let z := η^2+(δ*(1+ν))^2
  have hN : 0 ≤ δ*(1+ν) := mul_nonneg hδ.le (add_nonneg zero_le_one hν)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hL : Real.sqrt z ≤ ‖(η : ℂ)+((A+v : ℝ) : ℂ)*Complex.I‖ := by
    rw [Complex.norm_add_mul_I]
    apply Real.sqrt_le_sqrt
    dsimp only [z]
    exact add_le_add_right (pow_le_pow_left₀ hN hPlus 2) _
  have hR : Real.sqrt z ≤ ‖(η : ℂ)+((A-v : ℝ) : ℂ)*Complex.I‖ := by
    rw [Complex.norm_add_mul_I]
    apply Real.sqrt_le_sqrt
    dsimp only [z]
    have hSq := pow_le_pow_left₀ hN hMinus 2
    rw [sq_abs] at hSq
    exact add_le_add_right hSq _
  have hδSq : δ^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hδ.le hδ₁ 2
  have hA := mul_le_mul_of_nonneg_right hδSq (sq_nonneg η)
  have hT := mul_le_mul_of_nonneg_left
    (show 1+ν^2 ≤ (1+ν)^2 by nlinarith) (sq_nonneg δ)
  calc
    _ ≤ z := by dsimp only [z]; nlinarith [hA,hT]
    _ = Real.sqrt z*Real.sqrt z := (Real.mul_self_sqrt hz).symm
    _ ≤ ‖exteriorPrincipalSymbol η A v‖ := by
      rw [exteriorPrincipalSymbol_factorization,norm_mul]
      exact mul_le_mul hL hR (Real.sqrt_nonneg _) (norm_nonneg _)

/-- The reciprocal of the principal symbol has order minus two. -/
theorem norm_inv_exteriorPrincipalSymbol_le (η A v ν : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hν : 0 ≤ ν)
    (hPlus : δ*(1+ν) ≤ A+v) (hMinus : δ*(1+ν) ≤ |A-v|) :
    ‖(exteriorPrincipalSymbol η A v)⁻¹‖ ≤ 1/(δ^2*(1+η^2+ν^2)) := by
  have h := norm_exteriorPrincipalSymbol_ge η A v ν hδ hδ₁ hν hPlus hMinus
  have hPos : 0 < δ^2*(1+η^2+ν^2) := by positivity
  rw [norm_inv,one_div]
  exact (inv_le_inv₀ (hPos.trans_le h) hPos).mpr h

end PeriodicAcoustic.Class20
