import PeriodicAcoustic.Class97AlignedRationalTransport
import PeriodicAcoustic.PointwiseArrayEllipticity
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The rational-coordinate construction retains uniform ellipticity. -/

noncomputable section

open UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class97

private theorem real_quadratic_sum (B : Matrix (Fin 3) (Fin 3) ℝ) (v : Phase) :
    (∑ i, ∑ j, B i j * (v i * v j)) = v ⬝ᵥ (B *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A positive scalar times the transported positive tensor has a
uniform ellipticity constant whenever its entries are continuous. -/
theorem inverseJacobianScaled_elliptic
    (χ ψ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (B : Field) (hSym : ∀ x i j, B x i j = B x j i)
    (hB : positiveField B) (s : Cell → ℝ) (hs : ∀ x, 0 < s x)
    (hCont : ∀ i j, Continuous (fun x => inverseJacobianScaled χ B s x i j)) :
    ∃ a > 0, RealElliptic (inverseJacobianScaled χ B s) a := by
  apply (positiveField_iff_uniform hCont).mp
  intro x v hv
  let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix χ x
  let J := D⁻¹
  let C : Matrix (Fin 3) (Fin 3) ℝ := B (displacementMap χ x)
  have hC : C.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      exact hSym _ j i
    · intro u hu
      simpa only [star_trivial, ← real_quadratic_sum] using hB (displacementMap χ x) u hu
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr
    (abs_pos.mp (displacementJacobian_pos_of_inverse hχ hψ hl x))
  have hInv : IsUnit J.det := D.isUnit_nonsing_inv_det hD
  have hInjective : Function.Injective (Jᵀ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Jᵀ).isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_transpose J hInv))
  have hPos : (J * C * Jᵀ).PosDef := by
    have h := hC.conjTranspose_mul_mul_same (B := Jᵀ) hInjective
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h
  have hq := hPos.dotProduct_mulVec_pos hv
  change 0 < ∑ i, ∑ j, (s x * (J*C*Jᵀ) i j) * (v i*v j)
  simp_rw [mul_assoc, ← Finset.mul_sum, real_quadratic_sum]
  exact mul_pos (hs x) (by simpa only [star_trivial, Matrix.mul_assoc] using hq)

end PeriodicAcoustic.Class97
