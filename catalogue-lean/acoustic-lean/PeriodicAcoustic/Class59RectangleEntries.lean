import PeriodicAcoustic.Class59RetainedFourierOperator
import PeriodicAcoustic.Class59RectangleObstruction

/-! Exact Fourier entries of the two axial rows used by the Class 59
rectangle witness. -/

open Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class59

def rectangleCenterRow : RetainedRow := (0,false)
def rectangleOuterRow : RetainedRow := (2,false)

def rectangleRow (s : Bool) : RetainedRow :=
  if s then rectangleOuterRow else rectangleCenterRow

def rectangleDiagonalMeanQ (s : Bool) : ℚ := if s then 241/50 else 33/20

def rectangleDiagonalDirectionQ (s : Bool) (i : Fin 5) : ℚ :=
  if s then ![-3/2,0,-1/8,0,0] i else ![-3/10,0,-1/40,0,0] i

def rectangleCrossDirectionQ (s t : Bool) (i : Fin 5) : ℚ :=
  if s = t then rectangleDiagonalDirectionQ s i else if s ∧ i = 4 then 147/100 else 0

private theorem rectangleMean_checked :
    ∀ s t : Bool, retainedSignedCoefficient 0 (rectangleRow s) (rectangleRow t) =
      ⟨if s = t then rectangleDiagonalMeanQ s else 0,0⟩ := by
  decide +kernel

private theorem rectanglePositive_checked :
    ∀ (i : Fin 5) (s t : Bool), retainedSignedCoefficient (resonantShift i) (rectangleRow s) (rectangleRow t) =
      ⟨rectangleCrossDirectionQ s t i,0⟩ := by
  decide +kernel

private theorem rectangleNegative_checked :
    ∀ (i : Fin 5) (s t : Bool), retainedSignedCoefficient (-resonantShift i) (rectangleRow s) (rectangleRow t) =
      ⟨rectangleCrossDirectionQ t s i,0⟩ := by
  decide +kernel

theorem rectangleMean_coefficient (s t : Bool) :
    retainedComplexCoefficient 0 (rectangleRow s) (rectangleRow t) =
      ((if s = t then rectangleDiagonalMeanQ s else 0 : ℚ) : ℂ) := by
  rw [retainedComplexCoefficient_apply,rectangleMean_checked]
  exact GaussianRat.toComplex_real _

theorem rectanglePositive_coefficient (i : Fin 5) (s t : Bool) :
    retainedComplexCoefficient (resonantShift i) (rectangleRow s) (rectangleRow t) =
      (rectangleCrossDirectionQ s t i : ℂ) := by
  rw [retainedComplexCoefficient_apply,rectanglePositive_checked]
  exact GaussianRat.toComplex_real _

theorem rectangleNegative_coefficient (i : Fin 5) (s t : Bool) :
    retainedComplexCoefficient (-resonantShift i) (rectangleRow s) (rectangleRow t) =
      (rectangleCrossDirectionQ t s i : ℂ) := by
  rw [retainedComplexCoefficient_apply,rectangleNegative_checked]
  exact GaussianRat.toComplex_real _

end PeriodicAcoustic.Class59
