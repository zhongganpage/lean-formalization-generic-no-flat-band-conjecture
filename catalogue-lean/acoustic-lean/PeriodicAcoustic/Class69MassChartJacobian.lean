import PeriodicAcoustic.Class69TriangularMassChart
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The derivative of the exact conditional transport is triangular,
with determinant equal to the prescribed density. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Class69

def TriangularMassChart.coordinateMap {ρ : ℝ → ℝ → ℝ → ℝ} (C : TriangularMassChart ρ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![C.axial.map (x 0), (C.horizontal (x 0)).map (x 1), (C.vertical (x 0) (x 1)).map (x 2)]

def massChartDerivativeMatrix (D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => D (Pi.single j 1) i

private def coordinateLine (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  x+t • Pi.single j 1

private theorem coordinateLine_axis (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    coordinateLine x j t j = x j+t := by
  simp [coordinateLine]

private theorem coordinateLine_off_axis (x : Fin 3 → ℝ) {i j : Fin 3} (h : i ≠ j) (t : ℝ) :
    coordinateLine x j t i = x i := by
  simp [coordinateLine,Pi.single_eq_of_ne h]

private theorem massChartDerivativeMatrix_eq_of_line
    {ρ : ℝ → ℝ → ℝ → ℝ} (C : TriangularMassChart ρ)
    {x : Fin 3 → ℝ} {D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hD : HasFDerivAt C.coordinateMap D x) {i j : Fin 3} {d : ℝ}
    (hLine : HasDerivAt (fun s => C.coordinateMap (coordinateLine x j s) i) d 0) :
    massChartDerivativeMatrix D i j = d := by
  have hShift : HasDerivAt (coordinateLine x j) (Pi.single j 1) 0 := by
    have h := (hasDerivAt_const (0:ℝ) x).add
      ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single j (1:ℝ)))
    change HasDerivAt (coordinateLine x j) (0+(1:ℝ) • Pi.single j (1:ℝ)) 0 at h
    simpa only [one_smul,zero_add] using h
  have hx : coordinateLine x j 0 = x := by simp [coordinateLine]
  let p : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hResult := (p.hasFDerivAt.comp x hD).comp_hasDerivAt_of_eq 0 hShift hx.symm
  exact hResult.unique hLine

private theorem hasDerivAt_translated_opticalChart {J : ℝ → ℝ} (Q : AxialOpticalChart J) (x : ℝ) :
    HasDerivAt (fun s : ℝ => Q.map (x+s)) (J x) 0 := by
  have h := (hasDerivAt_const (0:ℝ) x).add (hasDerivAt_id (0:ℝ))
  have hp := (Q.deriv (x+0)).comp 0 h
  change HasDerivAt (fun s : ℝ => Q.map (x+s)) (J (x+0)*(0+1)) 0 at hp
  simpa only [add_zero,zero_add,mul_one] using hp

/-- If the joint derivative of the exact triangular map is taken at a
positive density point, its determinant equals the density there. -/
theorem TriangularMassChart.jacobian_det
    {ρ : ℝ → ℝ → ℝ → ℝ} (C : TriangularMassChart ρ)
    {x : Fin 3 → ℝ} {D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hD : HasFDerivAt C.coordinateMap D x)
    (h₀ : axialMass ρ (x 0) ≠ 0) (h₁ : verticalMass ρ (x 0) (x 1) ≠ 0) :
    (massChartDerivativeMatrix D).det = ρ (x 0) (x 1) (x 2) := by
  have off01 : massChartDerivativeMatrix D 0 1 = 0 :=
    massChartDerivativeMatrix_eq_of_line C hD (by
      simpa only [TriangularMassChart.coordinateMap, Matrix.cons_val_zero,
        coordinateLine_off_axis x (by decide : (0 : Fin 3) ≠ 1)]
        using hasDerivAt_const (0:ℝ) (C.axial.map (x 0)))
  have off02 : massChartDerivativeMatrix D 0 2 = 0 :=
    massChartDerivativeMatrix_eq_of_line C hD (by
      simpa only [TriangularMassChart.coordinateMap, Matrix.cons_val_zero,
        coordinateLine_off_axis x (by decide : (0 : Fin 3) ≠ 2)]
        using hasDerivAt_const (0:ℝ) (C.axial.map (x 0)))
  have off12 : massChartDerivativeMatrix D 1 2 = 0 :=
    massChartDerivativeMatrix_eq_of_line C hD (by
      change HasDerivAt (fun s => (C.horizontal (coordinateLine x 2 s 0)).map
        (coordinateLine x 2 s 1)) 0 0
      have hEq : (fun s => (C.horizontal (coordinateLine x 2 s 0)).map (coordinateLine x 2 s 1)) =
          fun _ => (C.horizontal (x 0)).map (x 1) := by
        funext s
        rw [coordinateLine_off_axis x (by decide : (0 : Fin 3) ≠ 2),
          coordinateLine_off_axis x (by decide : (1 : Fin 3) ≠ 2)]
      rw [hEq]
      exact hasDerivAt_const 0 ((C.horizontal (x 0)).map (x 1)))
  have diag0 : massChartDerivativeMatrix D 0 0 = axialMass ρ (x 0) :=
    massChartDerivativeMatrix_eq_of_line C hD (by
      change HasDerivAt (fun s => C.axial.map (coordinateLine x 0 s 0)) _ 0
      simpa only [coordinateLine_axis] using hasDerivAt_translated_opticalChart C.axial (x 0))
  have diag1 : massChartDerivativeMatrix D 1 1 = verticalMass ρ (x 0) (x 1)/axialMass ρ (x 0) :=
    massChartDerivativeMatrix_eq_of_line C hD (by
      change HasDerivAt (fun s => (C.horizontal (coordinateLine x 1 s 0)).map
        (coordinateLine x 1 s 1)) _ 0
      have hEq : (fun s => (C.horizontal (coordinateLine x 1 s 0)).map (coordinateLine x 1 s 1)) =
          fun s => (C.horizontal (x 0)).map (x 1+s) := by
        funext s
        rw [coordinateLine_off_axis x (by decide : (0 : Fin 3) ≠ 1),coordinateLine_axis]
      rw [hEq]
      exact hasDerivAt_translated_opticalChart (C.horizontal (x 0)) (x 1))
  have diag2 : massChartDerivativeMatrix D 2 2 = ρ (x 0) (x 1) (x 2)/verticalMass ρ (x 0) (x 1) :=
    massChartDerivativeMatrix_eq_of_line C hD (by
      change HasDerivAt (fun s => (C.vertical (coordinateLine x 2 s 0) (coordinateLine x 2 s 1)).map
        (coordinateLine x 2 s 2)) _ 0
      have hEq : (fun s => (C.vertical (coordinateLine x 2 s 0) (coordinateLine x 2 s 1)).map
          (coordinateLine x 2 s 2)) = fun s => (C.vertical (x 0) (x 1)).map (x 2+s) := by
        funext s
        rw [coordinateLine_off_axis x (by decide : (0 : Fin 3) ≠ 2),
          coordinateLine_off_axis x (by decide : (1 : Fin 3) ≠ 2),coordinateLine_axis]
      rw [hEq]
      exact hasDerivAt_translated_opticalChart (C.vertical (x 0) (x 1)) (x 2))
  rw [Matrix.det_fin_three,off01,off02,off12,diag0,diag1,diag2]
  simp only [zero_mul,mul_zero,sub_zero,add_zero]
  exact triangularMass_diagonal_product (x 0) (x 1) (x 2) h₀ h₁

end PeriodicAcoustic.Class69
