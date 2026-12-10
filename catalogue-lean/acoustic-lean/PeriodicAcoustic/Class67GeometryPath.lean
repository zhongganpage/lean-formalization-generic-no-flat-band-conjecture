import PeriodicAcoustic.Class67ClosedSlopeHighEnergy
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The simultaneous interpolation of the transverse metric and closed
mixed form is an exact polynomial path of physical tensors. -/

noncomputable section

open Polynomial UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class67

open Class43

/-- Interpolate the reference identity metric and zero slope to the
specified transverse metric and closed mixed form. -/
def geometryPath (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ s : ℝ) : Field :=
  closedSlopeMatchedField α
    (fun y i j => (1-s) * (if i = j then 1 else 0) + s * G y i j)
    (s • c) (s • ψ) γ

private theorem realCoordinateDeriv_smul (s : ℝ) (ψ : Cell → ℝ) (j : Fin 3) (x : Cell) :
    realCoordinateDeriv j (s • ψ) x = s * realCoordinateDeriv j ψ x := by
  exact deriv_const_mul_field s

private def horizontalPath (c : Fin 2 → ℝ) (ψ : Cell → ℝ)
    (x : Cell) (l : Fin 2) (i : Fin 3) : ℝ[X] :=
  Fin.cases (X * C (c l + realCoordinateDeriv l.succ ψ x))
    (fun j => C (if j = l then 1 else 0)) i

private theorem eval_horizontalPath (c : Fin 2 → ℝ) (ψ : Cell → ℝ)
    (x : Cell) (l : Fin 2) (i : Fin 3) (s : ℝ) :
    (horizontalPath c ψ x l i).eval s =
      horizontalLift (fun j => (s • c) j + realCoordinateDeriv j.succ (s • ψ) x) l i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [horizontalPath, Fin.cases_zero, eval_mul, eval_X, eval_C, horizontalLift,
      Pi.smul_apply, smul_eq_mul, realCoordinateDeriv_smul, mul_add]
  · simp only [horizontalPath, Fin.cases_succ, eval_C, horizontalLift]

/-- Explicit cubic-or-lower polynomial for one field entry of the
literal geometry path. Its coefficients use the unchanged laboratory
axial profile. -/
def geometryPathEntry (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ : ℝ) (x : Cell) (i j : Fin 3) : ℝ[X] :=
  C (if i = 0 ∧ j = 0 then α x else 0) +
    C (1 + γ * α x) * ∑ l, ∑ m,
      horizontalPath c ψ x l i *
        ((1 - X) * C (if l = m then 1 else 0) + X * C (G (transversePoint x) l m)) *
      horizontalPath c ψ x m j

theorem eval_geometryPathEntry (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ : ℝ) (x : Cell) (i j : Fin 3) (s : ℝ) :
    (geometryPathEntry α G c ψ γ x i j).eval s = geometryPath α G c ψ γ s x i j := by
  unfold geometryPathEntry geometryPath closedSlopeMatchedField closedSlopeField stationaryField
  simp only [eval_add, eval_mul, eval_C, eval_finsetSum, eval_sub, eval_one, eval_X, eval_horizontalPath]
  congr 2
  by_cases h : i = 0 ∧ j = 0 <;> simp [h]

theorem geometryPath_zero (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ : ℝ) :
    geometryPath α G c ψ γ 0 =
      stationaryMatchedField α (fun _ i j => if i = j then 1 else 0) 0 γ := by
  funext x i j
  simp [geometryPath, closedSlopeMatchedField, closedSlopeField, stationaryMatchedField,
    stationaryField, realCoordinateDeriv]
  left
  rfl

theorem geometryPath_one (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ : ℝ) :
    geometryPath α G c ψ γ 1 = closedSlopeMatchedField α G c ψ γ := by
  simp [geometryPath]

theorem natDegree_geometryPathEntry_le (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ : ℝ) (x : Cell) (i j : Fin 3) :
    (geometryPathEntry α G c ψ γ x i j).natDegree ≤ 3 := by
  have hX : (X : ℝ[X]).natDegree ≤ 1 := by simp
  have hC (z : ℝ) : (C z).natDegree ≤ 0 := by simp
  have hLift (l : Fin 2) (k : Fin 3) : (horizontalPath c ψ x l k).natDegree ≤ 1 := by
    refine Fin.cases ?_ (fun r => ?_) k
    · exact natDegree_mul_le_of_le hX (hC _)
    · exact (hC _).trans (by decide)
  have hMetric (l m : Fin 2) :
      (((1 - X) * C (if l = m then 1 else 0) + X * C (G (transversePoint x) l m)) : ℝ[X]).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · have hLinear : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      exact natDegree_mul_le_of_le hLinear (hC _)
    · exact natDegree_mul_le_of_le hX (hC _)
  unfold geometryPathEntry
  apply natDegree_add_le_of_degree_le (by simp)
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro l _
  apply natDegree_sum_le_of_forall_le
  intro m _
  exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (hLift l i) (hMetric l m)) (hLift m j)

end PeriodicAcoustic.Class67
