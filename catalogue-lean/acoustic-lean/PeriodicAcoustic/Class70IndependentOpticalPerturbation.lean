import PeriodicAcoustic.Class70IndependentOpticalGauge

/-! Additive perturbations after the actual optical transport. The
inverse Jacobian factor is entirely absorbed by the same half-density. -/

noncomputable section

open UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.Class70

def normalizedAngularPrincipalError {J : Fin 2 → ℝ → ℝ}
    {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) (α : Cell → ℝ) (R : Field) (x : Cell) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let y := displacementMap D.inverse x
  let P := Matrix.of (displacementMatrix D.forward y)
  (α y)⁻¹ • (P * Matrix.of (R y) * Pᵀ)

theorem independentProfile_pushed_perturbation
    (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hα : ∀ x, 0 < α x) (hu : ∀ j z, 0 < u j z)
    {C : ∀ j, AxialOpticalChart (independentOpticalJacobian u j)}
    (D : AngularOpticalDisplacement C) (R : Field) (x : Cell) :
    D.pushedField (independentProfileField α b u N + R) x =
      independentOpticalHalfDensity D α x ^ 2 •
        (Matrix.of (independentOpticalReference b u N x)+normalizedAngularPrincipalError D α R x) := by
  let y := displacementMap D.inverse x
  let ρ := displacementJacobian D.inverse x
  let P := Matrix.of (displacementMatrix D.forward y)
  let B := Matrix.of (independentProfileField α b u N y)
  let S := Matrix.of (R y)
  have hSquare : independentOpticalHalfDensity D α x ^ 2 = α y*ρ := by
    have hρ := displacementJacobian_pos_of_inverse D.smooth_inverse D.smooth_forward D.right x
    exact Real.sq_sqrt (mul_pos (hα _) hρ).le
  have hInv : (α y*ρ)*(α y)⁻¹ = ρ := by field_simp [(hα y).ne']
  have h := independentProfile_pushed_angularPrincipal α b u N hu D x
  change ρ • (P*B*Pᵀ) =
    (α y*ρ) • Matrix.of (independentOpticalReference b u N x) at h
  change ρ • (P*(B+S)*Pᵀ) =
    independentOpticalHalfDensity D α x ^ 2 •
      (Matrix.of (independentOpticalReference b u N x)+(α y)⁻¹ • (P*S*Pᵀ))
  rw [hSquare,Matrix.mul_add,Matrix.add_mul,smul_add,smul_add,h,smul_smul,hInv]

end PeriodicAcoustic.Class70

