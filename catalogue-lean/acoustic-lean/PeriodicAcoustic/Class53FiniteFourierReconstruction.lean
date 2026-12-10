import PeriodicAcoustic.Class53MatrixFourierEnvelope

/-! Consolidate repeated Fourier offsets by their actual matrix Fourier
coefficients, and identify the coefficients of the adjoint field. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- The set of offsets of a finite matrix stencil, without repetitions. -/
def matrixStencilOffsetSet (L : MatrixStencil) : Finset Index :=
  (L.map Prod.fst).toFinset

theorem matrixFourierCoefficient_stencil_cons (p : Index × MaterialMatrix) (L : MatrixStencil) (r : Index) :
    matrixFourierCoefficient (matrixStencilValue (p::L)) r =
      (if p.1 = r then p.2 else 0)+matrixFourierCoefficient (matrixStencilValue L) r := by
  rw [matrixFourierCoefficient_stencil, matrixFourierCoefficient_stencil]
  by_cases h : p.1 = r <;> simp [h]

/-- The pointwise matrix field is reconstructed from its consolidated
coefficients on any finite set containing its offsets. -/
theorem matrixStencilValue_eq_sum_coefficients (L : MatrixStencil) (S : Finset Index)
    (hS : matrixStencilOffsetSet L ⊆ S) (x : Cell) :
    matrixStencilValue L x =
      ∑ r ∈ S, mFourier r x • matrixFourierCoefficient (matrixStencilValue L) r := by
  classical
  induction L with
  | nil =>
    simp [matrixStencilValue_nil, matrixFourierCoefficient_stencil]
  | cons p L ih =>
    have hp : p.1 ∈ S := hS (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp,rfl⟩))
    have hL : matrixStencilOffsetSet L ⊆ S := by
      intro r hr
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      exact hS (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, List.mem_cons_of_mem p hq, rfl⟩))
    rw [matrixStencilValue_cons, ih hL]
    simp_rw [matrixFourierCoefficient_stencil_cons, smul_add, Finset.sum_add_distrib, smul_ite,
      smul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hp]

/-- Adjoint of a matrix Fourier polynomial reverses its offsets and
takes the conjugate transpose of each matrix coefficient. -/
def matrixStencilAdjoint (L : MatrixStencil) : MatrixStencil :=
  L.map fun p => (-p.1, p.2ᴴ)

theorem matrixStencilAdjoint_value (L : MatrixStencil) (x : Cell) :
    matrixStencilValue (matrixStencilAdjoint L) x = (matrixStencilValue L x)ᴴ := by
  induction L with
  | nil => simp [matrixStencilAdjoint, matrixStencilValue_nil]
  | cons p L ih =>
    change matrixStencilValue ((-p.1,p.2ᴴ)::matrixStencilAdjoint L) x = _
    rw [matrixStencilValue_cons, matrixStencilValue_cons, ih,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, mFourier_neg]
    rfl

theorem matrixFourierCoefficient_stencilAdjoint (L : MatrixStencil) (r : Index) :
    matrixFourierCoefficient (matrixStencilValue (matrixStencilAdjoint L)) r =
      (matrixFourierCoefficient (matrixStencilValue L) (-r))ᴴ := by
  induction L with
  | nil =>
    simp [matrixStencilAdjoint, matrixFourierCoefficient_stencil]
  | cons p L ih =>
    change matrixFourierCoefficient (matrixStencilValue ((-p.1,p.2ᴴ)::matrixStencilAdjoint L)) r = _
    rw [matrixFourierCoefficient_stencil_cons, matrixFourierCoefficient_stencil_cons, ih,
      Matrix.conjTranspose_add]
    have h : -p.1 = r ↔ p.1 = -r := neg_eq_iff_eq_neg
    by_cases hp : p.1 = -r <;> simp [h,hp]

/-- For a Hermitian field, actual opposite Fourier coefficients are
adjoints, regardless of the input stencil's list representation. -/
theorem matrixFourierCoefficient_neg_eq_adjoint (L : MatrixStencil)
    (hL : ∀ x, (matrixStencilValue L x).IsHermitian) (r : Index) :
    matrixFourierCoefficient (matrixStencilValue L) (-r) =
      (matrixFourierCoefficient (matrixStencilValue L) r)ᴴ := by
  have h : matrixStencilValue (matrixStencilAdjoint L) = matrixStencilValue L :=
    funext (fun x => (matrixStencilAdjoint_value L x).trans (hL x).eq)
  have h' := matrixFourierCoefficient_stencilAdjoint L (-r)
  rwa [h, neg_neg] at h'

theorem matrixFourierCoefficient_zero_isHermitian (L : MatrixStencil)
    (hL : ∀ x, (matrixStencilValue L x).IsHermitian) :
    (matrixFourierCoefficient (matrixStencilValue L) 0).IsHermitian := by
  change (matrixFourierCoefficient (matrixStencilValue L) 0)ᴴ =
    matrixFourierCoefficient (matrixStencilValue L) 0
  simpa only [neg_zero] using (matrixFourierCoefficient_neg_eq_adjoint L hL 0).symm

end PeriodicAcoustic.Class53
