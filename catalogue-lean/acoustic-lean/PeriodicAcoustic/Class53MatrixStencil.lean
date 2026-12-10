import PeriodicAcoustic.Class52PhysicalSquares

/-! A finite matrix stencil on the physical shifted gradient. Both its
matrix multiplication on the torus and every Fourier output are exact. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

abbrev MaterialMatrix := Matrix (Fin 3) (Fin 3) ℂ
abbrev MatrixStencil := List (Index × MaterialMatrix)

private def matrixStencilChannel (L : MatrixStencil) (i j : Fin 3) : List (Index × ℂ) :=
  L.map fun p => (p.1,p.2 i j)

/-- The matrix trigonometric polynomial at the physical torus point. -/
def matrixStencilValue (L : MatrixStencil) (x : Cell) : MaterialMatrix :=
  fun i j => Class52.stencilValue (matrixStencilChannel L i j) x

/-- Apply the finite matrix stencil to the three physical L² components. -/
def matrixStencilApply (L : MatrixStencil) (f : Fin 3 → CellL2) (i : Fin 3) : CellL2 :=
  ∑ j, Class52.stencilOperator (matrixStencilChannel L i j) (f j)

theorem matrixStencilApply_ae (L : MatrixStencil) (f : Fin 3 → CellL2) (i : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell),
      matrixStencilApply L f i x = (matrixStencilValue L x *ᵥ fun j => f j x) i := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j : Fin 3 => Class52.stencilOperator (matrixStencilChannel L i j) (f j)),
    ae_all_iff.mpr (fun j => Class52.stencilOperator_ae (matrixStencilChannel L i j) (f j))]
    with x hsum hj
  change matrixStencilApply L f i x = _ at hsum
  rw [hsum]
  simp only [Finset.sum_apply,mulVec,dotProduct,matrixStencilValue,hj]

/-- A complete Fourier row of the square factor on the physical gradient.
The three input momentum coordinates and all stored offsets are retained. -/
def matrixStencilRow (L : MatrixStencil) (k : Phase) (c : Index → ℂ)
    (l : Index) (i : Fin 3) : ℂ :=
  ∑ j, (L.map (fun p => p.2 i j*((momentum k (l-p.1) j : ℂ)*c (l-p.1)))).sum

theorem matrixStencilApply_grad_coefficient (L : MatrixStencil) {k : Phase}
    (u : FormVector k) (l : Index) (i : Fin 3) :
    mFourierCoeff (matrixStencilApply L u.grad i) l =
      matrixStencilRow L k (mFourierCoeff u.val) l i := by
  rw [← coefficientCLM_apply]
  simp only [matrixStencilApply,map_sum,coefficientCLM_apply,Class52.stencilOperator_coefficient,
    matrixStencilChannel,List.map_map,Function.comp_def,matrixStencilRow,u.grad_coeff]

/-- Parseval for all output channels of a matrix square factor. -/
theorem matrixStencilRow_hasSum (L : MatrixStencil) {k : Phase} (u : FormVector k) :
    HasSum (fun l => ∑ i, ‖matrixStencilRow L k (mFourierCoeff u.val) l i‖^2)
      (∑ i, ‖matrixStencilApply L u.grad i‖^2) := by
  apply hasSum_sum
  intro i _
  simpa only [matrixStencilApply_grad_coefficient] using
    (Class49.Transverse.sq_sum (matrixStencilApply L u.grad i))

end PeriodicAcoustic.Class53
