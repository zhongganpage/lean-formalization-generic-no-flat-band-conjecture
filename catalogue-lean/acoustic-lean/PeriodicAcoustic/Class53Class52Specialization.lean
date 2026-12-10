import PeriodicAcoustic.Class53MatrixSquareForm

/-! The Class 52 physical benchmark is the axial-only instance of the
general complex matrix-square representation. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace PeriodicAcoustic.Class53

private def axialMatrix (z : ℂ) : MaterialMatrix :=
  Matrix.diagonal (Pi.single 0 z)

private theorem axialMatrix_apply (z : ℂ) (i j : Fin 3) :
    axialMatrix z i j = if i = 0 ∧ j = 0 then z else 0 := by
  by_cases hij : i = j
  · subst j
    simp [axialMatrix,Pi.single_apply]
  · have h : ¬ (i = 0 ∧ j = 0) := fun hh => hij (hh.1.trans hh.2.symm)
    rw [ite_eq_right h]
    exact Matrix.diagonal_apply_ne _ hij

private theorem axialMatrix_gram (z : ℂ) :
    (axialMatrix z)ᴴ*axialMatrix z = axialMatrix (Complex.normSq z : ℂ) := by
  unfold axialMatrix
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [Pi.star_apply,Pi.single_eq_same,Complex.star_def,Complex.normSq_eq_conj_mul_self]
  · simp [hi]

private def axialMatrixStencil (L : List (Index × ℂ)) : MatrixStencil :=
  L.map fun p => (p.1,axialMatrix p.2)

private theorem matrixStencilValue_axialMatrixStencil (L : List (Index × ℂ)) (x : Cell) :
    matrixStencilValue (axialMatrixStencil L) x = axialMatrix (Class52.stencilValue L x) := by
  ext i j
  change Class52.stencilValue ((L.map (fun p => (p.1,axialMatrix p.2))).map
      (fun p => (p.1,p.2 i j))) x = axialMatrix (Class52.stencilValue L x) i j
  rw [axialMatrix_apply]
  simp only [Class52.stencilValue,List.map_map,Function.comp_def,axialMatrix_apply]
  by_cases h : i = 0 ∧ j = 0
  · simp [h]
  · simp only [h,ite_false,zero_mul]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    rfl

/-- Exact input data for the generic comparison on the Class 49 tensor. -/
def class52WeightedMatrixSquares : WeightedMatrixSquares (Fin 5) where
  constant := Matrix.diagonal fun i => if i = 0 then ((1/50 : ℝ) : ℂ) else 1
  factor := fun j => axialMatrixStencil (Class52.squareStencil j)
  weight := fun j => (Class52.squareWeightNumerator j : ℝ)/200
  weight_nonneg := fun _ => by positivity

theorem class52WeightedMatrixSquares_field (x : Cell) :
    class52WeightedMatrixSquares.field x =
      Matrix.of (fun i j => (Class49.tensor.field x i j : ℂ)) := by
  ext i j
  rw [WeightedMatrixSquares.field,Matrix.of_apply,Class49.field_eq]
  simp only [class52WeightedMatrixSquares,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,matrixStencilValue_axialMatrixStencil,axialMatrix_gram,axialMatrix_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      simp only [Matrix.diagonal_apply_eq,ite_true,and_self,Class52.alpha_eq_positive_stencil_squares,
        Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum]
    · simp [Matrix.diagonal_apply_eq,hi]
  · have h : ¬ (i = 0 ∧ j = 0) := fun hh => hij (hh.1.trans hh.2.symm)
    simp [h,hij]

/-- The benchmark weak fibre is the materialized generic matrix-square form. -/
theorem class52_matrixWeakEnergy_eq {k : Phase} (u : FormVector k) :
    matrixWeakEnergy class52WeightedMatrixSquares.field u =
      (weakForm Class49.tensor.field u u).re := by
  have h := funext class52WeightedMatrixSquares_field
  rw [h]
  exact matrixWeakEnergy_of_real Class49.tensor.field Class49.tensor.boundedField u

end PeriodicAcoustic.Class53
