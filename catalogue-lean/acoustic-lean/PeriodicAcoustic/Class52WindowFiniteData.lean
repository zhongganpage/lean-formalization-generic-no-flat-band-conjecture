import PeriodicAcoustic.Class52WindowTable
import PeriodicAcoustic.Class52IndexGeometry
import PeriodicAcoustic.Class52FiniteMatrix
import Mathlib.Analysis.Matrix.Spectrum

/-! Literal table rows specialized to their exact padded input sets and
the two endpoint matrices. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class52

namespace WindowRow

/-- Use the same source padding for the upper and lower Class 52 matrices. -/
def indices (r : WindowRow) : Finset Index :=
  class52Padded r.gamma1 r.gamma2 r.upper r.padding

theorem indices_nonzero_axial (r : WindowRow) {n : Index} (hn : n ∈ r.indices) : n 0 ≠ 0 :=
  class52Padded_nonzero_axial _ _ _ _ hn

/-- All outputs reached by the finite trial space enter the upper matrix. -/
def upperOutputs (r : WindowRow) (j : Fin 5) : Finset Index :=
  reachedStencilOutputs (squareStencil j) r.indices

/-- The lower matrix keeps only the reached outputs whose differentiated
inputs are all in the padded set. -/
def lowerOutputs (r : WindowRow) (j : Fin 5) : Finset Index := by
  classical
  exact (r.upperOutputs j).filter (retainStencilOutput (squareStencil j) r.indices)

theorem mem_lowerOutputs_iff (r : WindowRow) (j : Fin 5) (n : Index) :
    n ∈ r.lowerOutputs j ↔ n ∈ r.upperOutputs j ∧ retainStencilOutput (squareStencil j) r.indices n := by
  classical
  exact Finset.mem_filter

/-- Upper comparison shifted by the source table's lower endpoint. -/
def upperMatrix (r : WindowRow) : Matrix r.indices r.indices ℂ :=
  finiteStencilMatrix r.gamma1 r.gamma2 r.lower r.indices r.upperOutputs

/-- Lower comparison shifted by the source table's upper endpoint. -/
def lowerMatrix (r : WindowRow) : Matrix r.indices r.indices ℂ :=
  finiteStencilMatrix r.gamma1 r.gamma2 r.upper r.indices r.lowerOutputs

theorem upperMatrix_isHermitian (r : WindowRow) : r.upperMatrix.IsHermitian :=
  finiteStencilMatrix_isHermitian _ _ _ _ _

theorem lowerMatrix_isHermitian (r : WindowRow) : r.lowerMatrix.IsHermitian :=
  finiteStencilMatrix_isHermitian _ _ _ _ _

def upperNegativeCount (r : WindowRow) : ℕ :=
  {j | r.upperMatrix_isHermitian.eigenvalues j < 0}.ncard

def lowerNegativeCount (r : WindowRow) : ℕ :=
  {j | r.lowerMatrix_isHermitian.eigenvalues j < 0}.ncard

/-- The finite inertia obligations supplied by a matrix certificate.
The row data specify the target count separately from these facts. -/
def EndpointInertia (r : WindowRow) : Prop :=
  r.upperNegativeCount = r.negativeCount ∧ r.lowerNegativeCount = r.negativeCount ∧
    (∀ j, r.upperMatrix_isHermitian.eigenvalues j ≠ 0) ∧
      ∀ j, r.lowerMatrix_isHermitian.eigenvalues j ≠ 0

theorem EndpointInertia.matching_counts {r : WindowRow} (h : r.EndpointInertia) :
    r.upperNegativeCount = r.lowerNegativeCount :=
  h.1.trans h.2.1.symm

end WindowRow

/-- Each published row includes every active Fourier index whose diagonal
is at most its upper endpoint. -/
theorem windowRow_indices_complete (i : Fin 14) (n : Index) (hn : n 0 ≠ 0)
    (hd : physicalStencilDiagonal (windowRow i).gamma1 (windowRow i).gamma2 n ≤
      ((windowRow i).upper : ℝ)) :
    n ∈ (windowRow i).indices :=
  class52Padded_complete _ _ _ _ (windowRow_gamma1_range i) (windowRow_gamma2_range i)
    (windowRow_upper_le i) n hn hd

/-- The diagonal part of each matrix multiplied by 100 is an integer.
Equivalently, the source's 50-scaled diagonal is a half-integer. -/
theorem windowRow_diagonal_halfInteger (r : WindowRow) (e : ℕ) (n : Index) :
    100*(rationalStencilDiagonal r.gamma1 r.gamma2 n-(e : ℚ)/100) =
      (((8*(n 0)^2 + 25*(4*n 1+(r.gamma1Twice : ℤ))^2 +
        25*(4*n 2+(r.gamma2Twice : ℤ))^2-(e : ℤ)) : ℤ) : ℚ) := by
  unfold rationalStencilDiagonal WindowRow.gamma1 WindowRow.gamma2
  push_cast
  ring

end PeriodicAcoustic.Class52
