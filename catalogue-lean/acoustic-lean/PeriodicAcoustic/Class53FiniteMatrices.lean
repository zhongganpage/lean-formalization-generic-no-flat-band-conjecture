import PeriodicAcoustic.Class53FiniteComparisons
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! The exact finite upper and lower comparisons are Hermitian matrices
with one Gram contribution for each retained stencil channel. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Class53

private def finiteMatrixStencilRowLinear (L : MatrixStencil) (k : Phase) (F : Finset Index)
    (l : Index) (i : Fin 3) : (F → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j, (L.map fun p => if h : l-p.1 ∈ F then
      (p.2 i j*(momentum k (l-p.1) j : ℂ)) • LinearMap.proj (⟨l-p.1,h⟩ : F) else 0).sum

private theorem finiteMatrixStencilRowLinear_apply (L : MatrixStencil) (k : Phase)
    (F : Finset Index) (l : Index) (i : Fin 3) (z : F → ℂ) :
    finiteMatrixStencilRowLinear L k F l i z = finiteMatrixStencilRow L k F z l i := by
  simp only [finiteMatrixStencilRowLinear,finiteMatrixStencilRow,matrixStencilRow,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply]
    rw [ih]
    by_cases h : l-p.1 ∈ F
    · simp [h,Class52.extendCoefficients,mul_assoc]
    · simp [h,Class52.extendCoefficients]

private def finiteMatrixStencilColumn (L : MatrixStencil) (k : Phase) (F : Finset Index)
    (l : Index) (i : Fin 3) (r : F) : ℂ :=
  finiteMatrixStencilRowLinear L k F l i (Pi.single r 1)

private theorem sum_mul_finiteMatrixStencilColumn (L : MatrixStencil) (k : Phase)
    (F : Finset Index) (l : Index) (i : Fin 3) (z : F → ℂ) :
    (∑ r : F, z r*finiteMatrixStencilColumn L k F l i r) =
      finiteMatrixStencilRow L k F z l i := by
  rw [← finiteMatrixStencilRowLinear_apply]
  simp only [finiteMatrixStencilColumn,← smul_eq_mul (z _) ((_ : ℂ)),← map_smul,← map_sum]
  congr 1
  ext r
  simp [Pi.single_apply]

/-- The finite shifted matrix. All reached outputs give the upper
comparison, while wholly retained outputs give the lower comparison. -/
def finiteMatrixSquareMatrix {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (k : Phase) (E : ℝ) (F : Finset Index) (O : ι → Finset Index) : Matrix F F ℂ :=
  Matrix.diagonal (fun r : F => ((constantMatrixDiagonal D.constant k r-E : ℝ) : ℂ))+
    ∑ j, ∑ l ∈ O j, ∑ i, (D.weight j : ℂ) •
      Matrix.gram ℂ (finiteMatrixStencilColumn (D.factor j) k F l i)

theorem finiteMatrixSquareMatrix_isHermitian {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) (E : ℝ) (F : Finset Index) (O : ι → Finset Index) :
    (finiteMatrixSquareMatrix D k E F O).IsHermitian := by
  unfold finiteMatrixSquareMatrix
  apply IsHermitian.add
  · apply isHermitian_diagonal_iff.mpr
    intro r
    exact Complex.conj_ofReal _
  · apply isSelfAdjoint_sum
    intro j _
    apply isSelfAdjoint_sum
    intro l _
    apply isSelfAdjoint_sum
    intro i _
    exact (Matrix.isHermitian_gram ℂ _).smul (Complex.conj_ofReal _)

/-- Exact quadratic form of the Hermitian finite comparison. -/
theorem finiteMatrixSquareMatrix_quadratic {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) (E : ℝ) (F : Finset Index) (O : ι → Finset Index)
    (z : F → ℂ) :
    (star z ⬝ᵥ finiteMatrixSquareMatrix D k E F O *ᵥ z).re =
      finiteMatrixSquareForm D k E F O z := by
  have hD :
      (star z ⬝ᵥ Matrix.diagonal (fun r : F =>
        ((constantMatrixDiagonal D.constant k r-E : ℝ) : ℂ)) *ᵥ z).re =
        ∑ r : F, (constantMatrixDiagonal D.constant k r-E)*‖z r‖^2 := by
    simp only [dotProduct,Complex.re_sum,Pi.star_apply,Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_left_comm]
    change (((constantMatrixDiagonal D.constant k r-E : ℝ) : ℂ)*(conj (z r)*z r)).re = _
    rw [mul_comm (conj (z r)),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  have hG (j : ι) (l : Index) (i : Fin 3) :
      (star z ⬝ᵥ (((D.weight j : ℂ) •
        Matrix.gram ℂ (finiteMatrixStencilColumn (D.factor j) k F l i))) *ᵥ z).re =
        D.weight j*‖finiteMatrixStencilRow (D.factor j) k F z l i‖^2 := by
    rw [Matrix.smul_mulVec,dotProduct_smul,Matrix.star_dotProduct_gram_mulVec]
    simp only [smul_eq_mul,sum_mul_finiteMatrixStencilColumn,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rw [← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner]
  unfold finiteMatrixSquareMatrix finiteMatrixSquareForm
  simp only [Matrix.add_mulVec,dotProduct_add,Complex.add_re,Matrix.sum_mulVec,
    dotProduct_sum,Complex.re_sum,Finset.mul_sum]
  exact congrArg₂ (·+·) hD (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl (fun i _ => hG j l i))

end PeriodicAcoustic.Class53
