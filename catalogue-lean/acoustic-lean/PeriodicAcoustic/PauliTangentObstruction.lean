import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-! A matrix amplification can be invertible when every scalar direction is singular. -/

noncomputable section

open scoped Kronecker ComplexConjugate

namespace PeriodicAcoustic.InclinedTangent

private def J : GaussianInt := ⟨0, 1⟩

private def gaussianRotation : Fin 3 → Matrix (Fin 3) (Fin 3) GaussianInt :=
  ![!![0,0,0; 0,0,-J; 0,J,0], !![0,0,J; 0,0,0; -J,0,0], !![0,-J,0; J,0,0; 0,0,0]]

private def gaussianPauli : Fin 3 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![!![0,1; 1,0], !![0,-J; J,0], !![1,0; 0,-1]]

/-- `i` times the three real skew generators of rotations in dimension three. -/
def rotationGenerator (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (gaussianRotation i).map GaussianInt.toComplex

/-- The three Pauli matrices. -/
def pauliMatrix (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (gaussianPauli i).map GaussianInt.toComplex

theorem rotationGenerator_hermitian (i : Fin 3) : (rotationGenerator i).IsHermitian := by
  have h (a b c : Fin 3) : star (gaussianRotation a c b) = gaussianRotation a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  ext a b
  change conj ((gaussianRotation i b a : GaussianInt) : ℂ) = ((gaussianRotation i a b : GaussianInt) : ℂ)
  rw [← GaussianInt.toComplex_star, h]

/-- Even allowing all complex scalar coefficients leaves this scalar span singular. -/
theorem scalar_rotation_det_zero (a b c : ℂ) :
    (a • rotationGenerator 0 + b • rotationGenerator 1 + c • rotationGenerator 2).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [rotationGenerator, gaussianRotation, J, GaussianInt.toComplex_def]
  ring

private def gaussianAmplification : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) GaussianInt :=
  ∑ i : Fin 3, gaussianRotation i ⊗ₖ gaussianPauli i

/-- The same three generators have an invertible Pauli amplification. -/
theorem pauli_amplification_isUnit : IsUnit (∑ i : Fin 3, rotationGenerator i ⊗ₖ pauliMatrix i) := by
  have h : ∀ a b : Fin 3 × Fin 2,
      (gaussianAmplification * gaussianAmplification + gaussianAmplification) a b =
        (2 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) GaussianInt) a b := by
    rintro ⟨a,k⟩ ⟨b,l⟩
    fin_cases a <;> fin_cases k <;> fin_cases b <;> fin_cases l <;> decide
  have hG : gaussianAmplification * gaussianAmplification + gaussianAmplification = 2 := Matrix.ext h
  let M := ∑ i : Fin 3, rotationGenerator i ⊗ₖ pauliMatrix i
  have hM : GaussianInt.toComplex.mapMatrix gaussianAmplification = M := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp [gaussianAmplification, M, rotationGenerator, pauliMatrix, Matrix.sum_apply, map_sum, map_mul]
  have hPoly := congrArg GaussianInt.toComplex.mapMatrix hG
  rw [map_add, map_mul, map_ofNat, hM] at hPoly
  have hS : (1 / 2 : ℂ) • (2 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) = 1 := by
    ext a b
    by_cases he : a = b <;> simp [Matrix.ofNat_apply, Matrix.one_apply, he]
  let R := (1 / 2 : ℂ) • (M + 1)
  refine ⟨⟨M, R, ?_, ?_⟩, rfl⟩
  · simp only [R, mul_smul_comm, mul_add, mul_one, hPoly, hS]
  · simp only [R, smul_mul_assoc, add_mul, one_mul, hPoly, hS]

end PeriodicAcoustic.InclinedTangent

