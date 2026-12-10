import PeriodicAcoustic.Class59PhysicalBlockFourier
import PeriodicAcoustic.Class59SignedMomentum
import PeriodicAcoustic.Class38BridgeSliceEntries
import PeriodicAcoustic.Class56LiteralHarmonics
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The literal Hermitian eight-row matrix retained in the Class 59
divided signed form. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class59

abbrev RetainedRow := Fin 4 × Bool

def retainedLabel (i : RetainedRow) : ℤ := reflectedRow i.1 i.2

def axialCosineLoss (y : Class43.TransverseCell) : ℝ := 1-(fourier 1 (y 0)).re

def diagonalCosineLoss (y : Class43.TransverseCell) : ℝ :=
  1-(fourier 1 (y 0)*fourier 1 (y 1)).re

def signedBaseline (y : Class43.TransverseCell) : ℝ :=
  1/50+(1/10)*axialCosineLoss y+(1/20)*diagonalCosineLoss y

def retainedSquareDegree : Fin 3 → ℕ := ![2,1,1]

def retainedSquareCoeff (a : Fin 3) (y : Class43.TransverseCell) : ℝ :=
  ![49/100,(3/20)*axialCosineLoss y,(1/10)*axialCosineLoss y] a

def retainedSquarePhase (a : Fin 3) (y : Class43.TransverseCell) : ℂ :=
  ![fourier 1 (y 1),fourier 1 (y 0),-Complex.I*(fourier 1 (y 0)*fourier 1 (y 1))] a

def retainedSquarePhaseOnSide (a : Fin 3) (s : Bool) (y : Class43.TransverseCell) : ℂ :=
  if s then conj (retainedSquarePhase a y) else retainedSquarePhase a y

/-- The row factors keep outputs 1, 2, 3. The corresponding input is zero
when its index is outside the positive outer half. -/
def retainedSquareRow (a : Fin 3) (out : RetainedRow) (y : Class43.TransverseCell)
    (i : RetainedRow) : ℂ :=
  if i = out then 1
  else if i.2 = out.2 ∧ i.1 ≠ 0 ∧ i.1.val+retainedSquareDegree a = out.1.val then
    retainedSquarePhaseOnSide a out.2 y
  else 0

def retainedSquareWeight (a : Fin 3) (out : RetainedRow) (y : Class43.TransverseCell) : ℝ :=
  if out.1 = 0 then 0 else
    2*retainedSquareCoeff a y*((out.1.val : ℝ)+1/2-(retainedSquareDegree a : ℝ)/2)

def retainedDiagonal (y : Class43.TransverseCell) (i : RetainedRow) : ℝ :=
  if i.1 = 0 then Class56.axialAverage y else
    2*((i.1.val : ℝ)+1/2)*signedBaseline y

def retainedSquareGram (a : Fin 3) (out : RetainedRow) (y : Class43.TransverseCell) :
    Matrix RetainedRow RetainedRow ℂ :=
  fun i j => (retainedSquareWeight a out y : ℂ) *
    conj (retainedSquareRow a out y i) * retainedSquareRow a out y j

def retainedCenterEntries (y : Class43.TransverseCell) : Matrix RetainedRow RetainedRow ℂ :=
  fun i j => if i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0) then
    signedMomentumFactor (retainedLabel i) (retainedLabel j) *
      Class37.axialSliceFourierCoeff Class49.alpha y (retainedLabel i-retainedLabel j)
  else 0

/-- Baseline, literal retained positive-square outputs, and every center
crossing of the first two axial harmonics. -/
def retainedSignedMatrix (y : Class43.TransverseCell) : Matrix RetainedRow RetainedRow ℂ :=
  diagonal (fun i => (retainedDiagonal y i : ℂ)) +
    (∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareGram a out y) + retainedCenterEntries y

theorem retainedSquareWeight_nonneg (a : Fin 3) (out : RetainedRow)
    (y : Class43.TransverseCell) : 0 ≤ retainedSquareWeight a out y := by
  have hc : ‖(fourier 1 (y 0) : ℂ)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have hh := (Complex.abs_re_le_norm (fourier 1 (y 0))).trans_eq hc
  have hLoss : 0 ≤ axialCosineLoss y := by unfold axialCosineLoss; linarith only [(abs_le.mp hh).2]
  have hCoeff : 0 ≤ retainedSquareCoeff a y := by
    fin_cases a <;> (simp [retainedSquareCoeff]; positivity)
  unfold retainedSquareWeight
  split
  · exact le_rfl
  · rename_i h
    have ho : (1:ℝ) ≤ (out.1.val : ℝ) := by
      exact_mod_cast (show 1 ≤ out.1.val from Nat.one_le_iff_ne_zero.mpr (fun he => h (Fin.ext he)))
    have hDeg : (retainedSquareDegree a : ℝ) ≤ 2 := by
      fin_cases a <;> norm_num [retainedSquareDegree]
    exact mul_nonneg (mul_nonneg (by norm_num) hCoeff) (by linarith)

/-- The three retained dominant-square outputs, in their exact units. -/
theorem retainedDominant_weights (s : Bool) (y : Class43.TransverseCell) :
    retainedSquareWeight 0 (1,s) y = 49/100 ∧
    retainedSquareWeight 0 (2,s) y = 147/100 ∧
    retainedSquareWeight 0 (3,s) y = 245/100 := by
  norm_num [retainedSquareWeight,retainedSquareCoeff,retainedSquareDegree]; decide +kernel

theorem retainedDominant_third_row (s : Bool) (y : Class43.TransverseCell) (i : RetainedRow) :
    retainedSquareRow 0 (3,s) y i =
      if i = (3,s) then 1 else if i = (1,s) then retainedSquarePhaseOnSide 0 s y else 0 := by
  obtain ⟨i,b⟩ := i
  fin_cases i <;> cases b <;> cases s <;> simp [retainedSquareRow,retainedSquareDegree]

theorem retainedSquareGram_isHermitian (a : Fin 3) (out : RetainedRow)
    (y : Class43.TransverseCell) : (retainedSquareGram a out y).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj ((retainedSquareWeight a out y : ℂ) * conj (retainedSquareRow a out y j) *
    retainedSquareRow a out y i) = _
  simp only [retainedSquareGram,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  ring

theorem retainedCenterEntries_isHermitian (y : Class43.TransverseCell) :
    (retainedCenterEntries y).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (retainedCenterEntries y j i) = _
  have hSwap : j ≠ i ∧ (j.1 = 0 ∨ i.1 = 0) ↔ i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0) := by
    rw [ne_comm,or_comm]
  unfold retainedCenterEntries
  by_cases h : i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0)
  · rw [ite_eq_left h,ite_eq_left (hSwap.mpr h),map_mul,signedMomentumFactor_conj,
      ← Class38.axialSliceFourierCoeff_neg,neg_sub]
  · simp only [ite_eq_right h,ite_eq_right (fun hn => h (hSwap.mp hn)),map_zero]

theorem retainedSignedMatrix_isHermitian (y : Class43.TransverseCell) :
    (retainedSignedMatrix y).IsHermitian := by
  refine (?_ : (diagonal (fun i => (retainedDiagonal y i : ℂ))).IsHermitian).add
    (?_ : (∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareGram a out y).IsHermitian)
    |>.add (retainedCenterEntries_isHermitian y)
  · exact Matrix.isHermitian_diagonal_iff.mpr (fun _ => Complex.conj_ofReal _)
  · apply Matrix.IsHermitian.ext
    intro i j
    change conj ((∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareGram a out y) j i) = _
    simp only [Matrix.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro out _
    exact (retainedSquareGram_isHermitian a out y).apply i j

/-- The quadratic contribution of one retained output is its exact square. -/
theorem retainedSquareGram_quadratic (a : Fin 3) (out : RetainedRow)
    (y : Class43.TransverseCell) (u : RetainedRow → ℂ) :
    (star u ⬝ᵥ (retainedSquareGram a out y *ᵥ u)) =
      (retainedSquareWeight a out y : ℂ)*((‖∑ i, retainedSquareRow a out y i*u i‖^2 : ℝ) : ℂ) := by
  let v := fun i => retainedSquareRow a out y i*u i
  have h (i : RetainedRow) : (retainedSquareGram a out y *ᵥ u) i =
      ((retainedSquareWeight a out y : ℂ)*conj (retainedSquareRow a out y i)) * ∑ j, v j := by
    simp only [Matrix.mulVec,dotProduct,retainedSquareGram,Finset.mul_sum,v,mul_assoc]
  simp only [dotProduct,h,Pi.star_apply,Complex.star_def]
  calc
    _ = ∑ i, (retainedSquareWeight a out y : ℂ)*(conj (v i)*(∑ j, v j)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [v,map_mul]
      ring
    _ = (retainedSquareWeight a out y : ℂ)*((∑ i, conj (v i))*(∑ i, v i)) := by
      rw [← Finset.mul_sum,← Finset.sum_mul]
    _ = _ := by rw [← map_sum,mul_comm (conj (∑ i, v i)),Complex.mul_conj,Complex.normSq_eq_norm_sq]

end PeriodicAcoustic.Class59
