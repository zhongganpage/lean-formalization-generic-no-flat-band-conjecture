import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! The mixed linear-tail and quadratic recurrence preserves an
exponentially damped barrier when both normalized contributions fit. -/

noncomputable section

namespace PeriodicAcoustic.Class24

theorem stretched_mixed_recurrence_le_profile
    (u P s L : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hu : ∀ j, 0 ≤ u j) (hP : ∀ j, 0 ≤ P j)
    (hInit : u 0 ≤ ε*Real.exp (-s 0))
    (hStep : ∀ j, u (j+1) ≤ P j*(Real.exp (-L j)*u j+(u j)^2))
    (hLinear : ∀ j, P j*Real.exp (-(L j+s j-s (j+1))) ≤ 1/2)
    (hQuadratic : ∀ j, ε*P j*Real.exp (-(2*s j-s (j+1))) ≤ 1/2) :
    ∀ j, u j ≤ ε*Real.exp (-s j) := by
  intro j
  induction j with
  | zero => exact hInit
  | succ j ih =>
    let w := ε*Real.exp (-s j)
    let v := ε*Real.exp (-s (j+1))
    have hv : 0 ≤ v := mul_nonneg hε (Real.exp_nonneg _)
    have hExp₁ : Real.exp (-L j)*Real.exp (-s j) =
        Real.exp (-s (j+1))*Real.exp (-(L j+s j-s (j+1))) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    have hExp₂ : (Real.exp (-s j))^2 =
        Real.exp (-s (j+1))*Real.exp (-(2*s j-s (j+1))) := by
      rw [pow_two,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    have hLin : P j*(Real.exp (-L j)*w) ≤ v/2 := by
      calc
        _ = ε*(P j*(Real.exp (-L j)*Real.exp (-s j))) := by dsimp only [w]; ring
        _ = v*(P j*Real.exp (-(L j+s j-s (j+1)))) := by rw [hExp₁]; dsimp only [v]; ring
        _ ≤ v*(1/2) := mul_le_mul_of_nonneg_left (hLinear j) hv
        _ = _ := by ring
    have hQuad : P j*w^2 ≤ v/2 := by
      calc
        _ = ε^2*P j*(Real.exp (-s j))^2 := by dsimp only [w]; ring
        _ = v*(ε*P j*Real.exp (-(2*s j-s (j+1)))) := by rw [hExp₂]; dsimp only [v]; ring
        _ ≤ v*(1/2) := mul_le_mul_of_nonneg_left (hQuadratic j) hv
        _ = _ := by ring
    have hU : u j ≤ w := ih
    change u (j+1) ≤ v
    calc
      _ ≤ P j*(Real.exp (-L j)*u j+(u j)^2) := hStep j
      _ ≤ P j*(Real.exp (-L j)*w+w^2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hU (Real.exp_nonneg _))
            (pow_le_pow_left₀ (hu j) hU 2)) (hP j)
      _ = P j*(Real.exp (-L j)*w)+P j*w^2 := mul_add _ _ _
      _ ≤ v/2+v/2 := add_le_add hLin hQuad
      _ = _ := by ring

end PeriodicAcoustic.Class24
