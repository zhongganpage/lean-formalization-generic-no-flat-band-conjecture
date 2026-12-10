import PeriodicAcoustic.Class97RationalJacobian
import PeriodicAcoustic.AdjugateConductivity

/-! Exact weighted weak-fibre relation after the rational Jacobian clearing. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class97

open Class31

def inverseJacobianScaled (χ : Fin 3 → Cell → ℝ) (B : Field) (s : Cell → ℝ) : Field :=
  fun x i j => s x * inverseJacobianTensor χ B x i j

theorem inverseJacobianScaled_symmetric (χ : Fin 3 → Cell → ℝ) (B : Field) (s : Cell → ℝ)
    (hB : ∀ x i j, B x i j = B x j i) (x : Cell) (i j : Fin 3) :
    inverseJacobianScaled χ B s x i j = inverseJacobianScaled χ B s x j i := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix χ x
  let C : Matrix (Fin 3) (Fin 3) ℝ := B (displacementMap χ x)
  have hC : Cᵀ = C := by ext p q; exact hB _ q p
  have hs : (D⁻¹ * C * (D⁻¹)ᵀ)ᵀ = D⁻¹ * C * (D⁻¹)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hC, Matrix.mul_assoc]
  change s x * (D⁻¹ * C * (D⁻¹)ᵀ) i j = s x * (D⁻¹ * C * (D⁻¹)ᵀ) j i
  exact congrArg (fun a => s x * a) (congrFun (congrFun hs j) i)

def inverseJacobianTransported (χ ψ : Fin 3 → Cell → ℝ) (B : Field) (s : Cell → ℝ) : Field :=
  fun y i j => (s (displacementMap ψ y) / displacementJacobian χ (displacementMap ψ y)) *
    B y i j

/-- The physical tensor transports to the source reference multiplied by
the exact scalar divided by the forward absolute Jacobian. The same Bloch
phase and the actual inverse-Jacobian mass are retained. -/
theorem inverseJacobianScaled_present_iff_weighted (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (B : Field) (s : Cell → ℝ) :
    ∃ hρ : BoundedPotential (displacementJacobian ψ), ∀ E k,
      Present (inverseJacobianScaled χ B s) k E ↔
        PresentWithPotential (inverseJacobianTransported χ ψ B s)
          (-(E : ℂ) • potentialOperator (displacementJacobian ψ) hρ) k 0 := by
  apply smooth_displacement_present_iff_weighted χ ψ hχ hψ hl hr
  intro x i j
  have hback : displacementMap ψ (displacementMap χ x) = x := by
    obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends, ← displacementLift_descends, hl]
  have hJ := displacementJacobian_pos_of_inverse hχ hψ hl x
  let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix χ x
  let C : Matrix (Fin 3) (Fin 3) ℝ := B (displacementMap χ x)
  let A : Matrix (Fin 3) (Fin 3) ℝ := inverseJacobianScaled χ B s x
  have hdet : IsUnit D.det := isUnit_iff_ne_zero.mpr (abs_pos.mp hJ)
  have hA : A = s x • (D⁻¹ * C * (D⁻¹)ᵀ) := rfl
  have hmat : D * A * Dᵀ = s x • C := by
    rw [hA, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      _ = (D * D⁻¹) * C * (D * D⁻¹)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C := by rw [Matrix.mul_nonsing_inv D hdet]; simp
  have hp : (D * A * Dᵀ) i j = ∑ p, ∑ r, D i p * A p r * D j r := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
  change displacementJacobian χ x * inverseJacobianTransported χ ψ B s (displacementMap χ x) i j =
    ∑ p, ∑ r, D i p * A p r * D j r
  rw [← hp, hmat, Matrix.smul_apply, smul_eq_mul, inverseJacobianTransported, hback]
  change _ = s x * B (displacementMap χ x) i j
  field_simp

/-- The same finite Fourier tensor obeys the exact weak-fibre coordinate law,
for every additional finite Fourier scalar and every real phase and energy. -/
theorem rational_coordinateClearing_present_iff
    (χ ψ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (hΦ : ∀ i, RationalFourier (mappedCoordinateCharacter (displacementMap χ) i))
    (B : Field) (hB : ∀ i j, FiniteRealFourier (fun x => B x i j)) :
    ∃ Q : Cell → ℂ, FiniteComplexFourier Q ∧ (∀ x, Q x ≠ 0) ∧
      ∀ p : Cell → ℝ, FiniteRealFourier p → (∀ x, 0 < p x) →
        let s x := p x * Complex.normSq (Q x)
        (∀ x, 0 < s x) ∧
        (∀ i j, FiniteRealFourier (fun x => inverseJacobianScaled χ B s x i j)) ∧
        ∃ hρ : BoundedPotential (displacementJacobian ψ), ∀ E k,
          Present (inverseJacobianScaled χ B s) k E ↔
            PresentWithPotential (inverseJacobianTransported χ ψ B s)
              (-(E : ℂ) • potentialOperator (displacementJacobian ψ) hρ) k 0 := by
  have hn (x : Cell) : Matrix.det (displacementMatrix χ x) ≠ 0 :=
    abs_pos.mp (displacementJacobian_pos_of_inverse hχ hψ hl x)
  obtain ⟨Q, hQ, hQ0, hf⟩ := rational_coordinateClearing χ hχ hΦ hn B hB
  refine ⟨Q, hQ, hQ0, fun p hp hpos => ⟨fun x => mul_pos (hpos x) (Complex.normSq_pos.mpr (hQ0 x)),
    fun i j => ?_, inverseJacobianScaled_present_iff_weighted χ ψ hχ hψ hl hr B _⟩⟩
  simpa only [inverseJacobianScaled, mul_assoc] using hf p hp i j

end PeriodicAcoustic.Class97
