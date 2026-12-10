import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.WholeSpaceLinearCovariance

/-! A higher axial harmonic can be placed in its short marked cell by
whole-space linear covariance. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class35

open Class43
attribute [local instance] circleHaarMeasureSpace

/-- Multiplication by the axial covering degree, leaving both transverse
coordinates fixed in the unit torus. -/
def axialCoverCell (m : ℕ) (x : Cell) : Cell := ![m • x 0, x 1, x 2]

theorem axialCoverCell_continuous (m : ℕ) : Continuous (axialCoverCell m) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_nsmul m).comp (continuous_apply (0 : Fin 3))
  · exact continuous_apply (1 : Fin 3)
  · exact continuous_apply (2 : Fin 3)

private def axialCoverLinear (m : ℕ) (hm : 0 < m) : Phase ≃ₗ[ℝ] Phase where
  toFun x := ![(m : ℝ) * x 0, x 1, x 2]
  invFun x := ![x 0 / (m : ℝ), x 1, x 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply, mul_add]
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  left_inv x := by
    have hn : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hm)
    funext i
    fin_cases i <;> simp [mul_comm (m : ℝ), hn]
  right_inv x := by
    have hn : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hm)
    funext i
    fin_cases i <;> simp [mul_comm (m : ℝ), hn]

/-- The physical axial dilation from the long cell into short-cell units. -/
def axialCoverChart (m : ℕ) (hm : 0 < m) : EuclideanLinearChart :=
  (axialCoverLinear m hm).toContinuousLinearEquiv

@[simp] theorem axialCoverChart_apply (m : ℕ) (hm : 0 < m) (x : Phase) :
    axialCoverChart m hm x = ![(m : ℝ) * x 0, x 1, x 2] := rfl

theorem axialCoverCell_torusProjection (m : ℕ) (hm : 0 < m) (x : Phase) :
    axialCoverCell m (torusProjection x) = torusProjection (axialCoverChart m hm x) := by
  funext i
  fin_cases i
  · change m • (x 0 : UnitAddCircle) = (↑((m : ℝ) * x 0) : UnitAddCircle)
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  · rfl
  · rfl

private theorem transversePoint_axialCoverCell (m : ℕ) (x : Cell) :
    transversePoint (axialCoverCell m x) = transversePoint x := by
  funext j
  fin_cases j <;> rfl

/-- The normalized short cell multiplies the axial profile by the square
of the covering degree and the stationary slope by that degree. -/
theorem axialCoverChart_conductivity (m : ℕ) (hm : 0 < m) (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) :
    (axialCoverChart m hm).ConductivityRelation
      (stationaryField (α ∘ axialCoverCell m) G c)
      (stationaryField (fun x => (m : ℝ)^2 * α x) G (fun j => (m : ℝ) * c j)) := by
  intro x i j
  have htrans : transversePoint (torusProjection (axialCoverChart m hm x)) =
      transversePoint (torusProjection x) := by
    rw [← axialCoverCell_torusProjection m hm, transversePoint_axialCoverCell]
  have h₁ (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 1 = f 0 := rfl
  have h₂ (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 2 = f 1 := rfl
  have halpha : (α ∘ axialCoverCell m) (torusProjection x) =
      α (torusProjection (axialCoverChart m hm x)) :=
    congrArg α (axialCoverCell_torusProjection m hm x)
  change α (axialCoverCell m (torusProjection x)) = _ at halpha
  rw [axialCoverChart_apply] at htrans halpha
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, coordinateUnit, Pi.single_apply, stationaryField,
      horizontalLift, h₁, h₂, htrans, halpha] <;> ring

/-- Flatness is exactly invariant under passage to the short marked cell.
The statement also applies to profiles with more than one harmonic. -/
theorem flat_iff_axialCover (m : ℕ) (hm : 0 < m) (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hα : Continuous α) (hαpos : ∀ x, 0 < α x)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j)) (E : ℝ) :
    Flat (stationaryField (α ∘ axialCoverCell m) G c) E ↔
      Flat (stationaryField (fun x => (m : ℝ)^2 * α x) G (fun j => (m : ℝ) * c j)) E := by
  have hA := stationaryField_continuous (α ∘ axialCoverCell m) G c
    (hα.comp (axialCoverCell_continuous m)) hG
  have hB := stationaryField_continuous (fun x => (m : ℝ)^2 * α x) G (fun j => (m : ℝ) * c j)
    (continuous_const.mul hα) hG
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨a, ha, hellA⟩ := (positiveField_iff_uniform hA).mp
    (stationaryField_positive _ G c (fun x => hαpos (axialCoverCell m x)) hGpos)
  obtain ⟨b, hb, hellB⟩ := (positiveField_iff_uniform hB).mp
    (stationaryField_positive _ G _ (fun x => mul_pos (pow_pos hmr 2) (hαpos x)) hGpos)
  exact EuclideanLinearChart.flat_iff_of_linear_cover (axialCoverChart_conductivity m hm α G c)
    (continuous_boundedField hA) (continuous_boundedField hB) a b ha hb hellA hellB E

end PeriodicAcoustic.Class35
