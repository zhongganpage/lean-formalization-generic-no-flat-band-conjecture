import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Complex.Basic

/-! A nonsingular Fourier coefficient obstructs an exact axial sign cut. -/

noncomputable section

open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class97

/-- A Fourier matrix element across a fixed axial crossing. The real or
complex offsets can encode both the lattice shift and a fixed phase. -/
def crossingEntry (A : Matrix (Fin 3) (Fin 3) ℂ)
    (left right shift₁ shift₂ x y : ℂ) : ℂ :=
  ∑ i, ∑ j, (![left, x + shift₁, y + shift₂] : Fin 3 → ℂ) i *
    A i j * (![right, x, y] : Fin 3 → ℂ) j

/-- Vanishing of the crossing for the transverse lattice forces the
entire symmetric transverse block to vanish. Only six lattice points are needed. -/
theorem transverse_block_zero_of_crossing
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A 2 1 = A 1 2)
    (left right shift₁ shift₂ : ℂ)
    (hz : ∀ x y : ℤ, crossingEntry A left right shift₁ shift₂ x y = 0) :
    A 1 1 = 0 ∧ A 1 2 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = 0 := by
  have h00 := hz 0 0
  have h10 := hz 1 0
  have hm10 := hz (-1) 0
  have h01 := hz 0 1
  have h0m1 := hz 0 (-1)
  have h11 := hz 1 1
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, crossingEntry, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h00 h10 hm10 h01 h0m1 h11
  have hdiag₁ : A 1 1 = 0 := by
    linear_combination (h10 + hm10 - 2 * h00) / 2
  have hdiag₂ : A 2 2 = 0 := by
    linear_combination (h01 + h0m1 - 2 * h00) / 2
  have hoff : A 1 2 = 0 := by
    linear_combination (h11 - h10 - h01 + h00 - hA) / 2
  exact ⟨hdiag₁, hoff, hA.trans hoff, hdiag₂⟩

/-- In three dimensions every nonsingular symmetric shift with nonzero
axial component has a nonzero Fourier coupling across the cut. -/
theorem exists_crossing_of_det_ne_zero
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A 2 1 = A 1 2) (hdet : A.det ≠ 0)
    (left right shift₁ shift₂ : ℂ) :
    ∃ x y : ℤ, crossingEntry A left right shift₁ shift₂ x y ≠ 0 := by
  by_contra! h
  obtain ⟨h11, h12, h21, h22⟩ := transverse_block_zero_of_crossing A hA left right shift₁ shift₂ h
  apply hdet
  simp [Matrix.det_fin_three, h11, h12, h21, h22]

end PeriodicAcoustic.Class97
