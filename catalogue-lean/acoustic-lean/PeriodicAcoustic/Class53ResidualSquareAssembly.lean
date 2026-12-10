import PeriodicAcoustic.Class53ResidualPairSquares
import PeriodicAcoustic.Class53MatrixSquareForm

/-! Realize the exact residual completion as the weighted matrix stencils
used by the Class 53 physical form and finite comparisons. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

/-- The completed square has only a constant term and the supplied residual
frequency. -/
def residualPairStencil (t : ℝ) (g : Index) (R : MaterialMatrix) : MatrixStencil :=
  [(0, t • (1 : MaterialMatrix)), (g, R)]

theorem residualPairStencil_value (t : ℝ) (g : Index) (R : MaterialMatrix) (x : Cell) :
    matrixStencilValue (residualPairStencil t g R) x = residualPairFactor t R (mFourier g x) := by
  ext i j
  change ((t • (1 : MaterialMatrix)) i j)*mFourier (0 : Index) x +
    (R i j*mFourier g x+0) = (residualPairFactor t R (mFourier g x)) i j
  simp [residualPairFactor, mFourier_zero, mul_comm]

private theorem fourier_character_unit (g : Index) (x : Cell) :
    conj (mFourier g x)*mFourier g x = 1 := by
  have h : ‖mFourier g x‖ = 1 := by
    simp [mFourier, Fin.prod_univ_three, fourier_apply, Circle.norm_coe]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one]

/-- The original approximation square and each positive residual pair form
one exact weighted stencil representation. -/
def residualCompletedSquares {ι : Type*} (a : ℝ) (B : MatrixStencil) (R0 : MaterialMatrix)
    [Fintype ι] (g : ι → Index) (R : ι → MaterialMatrix) (t : ι → ℝ)
    (ht : ∀ j, 0 < t j) : WeightedMatrixSquares (Option ι) where
  constant := a • (1 : MaterialMatrix)+residualConstantRemnant a R0 R t
  factor := fun
    | none => B
    | some j => residualPairStencil (t j) (g j) (R j)
  weight := fun
    | none => 1
    | some j => (t j)⁻¹
  weight_nonneg := fun j => by
    cases j with
    | none => exact zero_le_one
    | some j => exact inv_nonneg.mpr (ht j).le

/-- Completing the residual squares reproduces the given finite Fourier
coefficient exactly at every physical point. -/
theorem residualCompletedSquares_field {ι : Type*} [Fintype ι] (a : ℝ)
    (B : MatrixStencil) (R0 : MaterialMatrix) (g : ι → Index)
    (R : ι → MaterialMatrix) (t : ι → ℝ) (ht : ∀ j, 0 < t j) (x : Cell) :
    (residualCompletedSquares a B R0 g R t ht).field x =
      (2*a) • (1 : MaterialMatrix)+(matrixStencilValue B x)ᴴ*matrixStencilValue B x+R0+
      ∑ j : ι, ((mFourier (g j) x) • R j+conj (mFourier (g j) x) • (R j)ᴴ) := by
  simp only [WeightedMatrixSquares.field, residualCompletedSquares, Fintype.sum_option,
    Complex.ofReal_one, one_smul, residualPairStencil_value]
  have hSquare (j : ι) :
      (((t j)⁻¹ : ℝ) : ℂ) • ((residualPairFactor (t j) (R j) (mFourier (g j) x))ᴴ *
        residualPairFactor (t j) (R j) (mFourier (g j) x)) =
      residualPairConstant (t j) (R j)+mFourier (g j) x • R j+
        conj (mFourier (g j) x) • (R j)ᴴ := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal] using
      residualPair_square_identity (t j) (ht j).ne' (R j) (mFourier (g j) x)
      (fourier_character_unit (g j) x)
  simp_rw [hSquare, Finset.sum_add_distrib]
  rw [two_mul, add_smul]
  unfold residualConstantRemnant
  abel

/-- The constant part of the stencil factorization has a positive
remainder after subtracting the prescribed baseline aI. -/
theorem residualCompletedSquares_constant_remainder_posDef {ι : Type*} [Fintype ι]
    (a : ℝ) (B : MatrixStencil) (R0 : MaterialMatrix) (g : ι → Index)
    (R : ι → MaterialMatrix) (t : ι → ℝ) (hR0 : R0.IsHermitian) (ht : ∀ j, 0 < t j)
    (hSmall : ‖R0‖+∑ j, (t j+‖R j‖^2/t j) < a) :
    ((residualCompletedSquares a B R0 g R t ht).constant-a • (1 : MaterialMatrix)).PosDef := by
  rw [residualCompletedSquares, add_sub_cancel_left]
  exact residualConstantRemnant_posDef a R0 R t hR0 ht hSmall

/-- A nonzero residual coefficient admits the required positive rational
square scale between its norm and twice its norm. -/
theorem exists_rational_residual_scale {R : MaterialMatrix} (hR : R ≠ 0) :
    ∃ t : ℚ, ‖R‖ < (t : ℝ) ∧ (t : ℝ) < 2*‖R‖ :=
  exists_rat_btwn (by linarith only [norm_pos_iff.mpr hR])

/-- The simpler cost budget in the source also leaves a positive constant
remainder after completing all the residual squares. -/
theorem residualCompletedSquares_constant_remainder_posDef_of_twice_budget {ι : Type*} [Fintype ι]
    (a : ℝ) (B : MatrixStencil) (R0 : MaterialMatrix) (g : ι → Index)
    (R : ι → MaterialMatrix) (t : ι → ℝ) (hR0 : R0.IsHermitian) (ht : ∀ j, 0 < t j)
    (hScale : ∀ j, ‖R j‖ ≤ t j) (hSmall : ‖R0‖+∑ j, 2*t j < a) :
    ((residualCompletedSquares a B R0 g R t ht).constant-a • (1 : MaterialMatrix)).PosDef := by
  apply residualCompletedSquares_constant_remainder_posDef a B R0 g R t hR0 ht
  refine lt_of_le_of_lt ?_ hSmall
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  have hs := (sq_le_sq₀ (norm_nonneg (R j)) (ht j).le).mpr (hScale j)
  have hd : ‖R j‖^2/t j ≤ t j := (div_le_iff₀ (ht j)).mpr (by simpa only [pow_two] using hs)
  linarith only [hd]

end PeriodicAcoustic.Class53
