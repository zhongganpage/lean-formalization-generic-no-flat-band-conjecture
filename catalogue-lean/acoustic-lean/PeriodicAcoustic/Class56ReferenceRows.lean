import PeriodicAcoustic.Class56CutoffArithmetic
import PeriodicAcoustic.Class49RawSignPhysical
import PeriodicAcoustic.Class38FiniteHopOperator
import PeriodicAcoustic.Class39ReferencePartition

/-! The literal four reference blocks and exact normalized off-diagonal
row interactions of the fixed-coefficient weak pencil. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class31 Class38 Class39 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

/-- Negative outer block, the two individual centre rows, and positive
outer block, in that order. -/
def sourceReferenceGroup (n : ℤ) : Fin 4 :=
  if n ≤ -2 then 0 else if n = -1 then 1 else if n = 0 then 2 else 3

/-- The positive exterior combines the old singleton 1 and its tail. -/
def sourceReferenceProjection (j : Fin 4) : formGraph 0 →L[ℂ] formGraph 0 :=
  ![finiteReferenceGraphProjection 1 (-2),finiteReferenceGraphProjection 1 (-1),
    finiteReferenceGraphProjection 1 0,
    finiteReferenceGraphProjection 1 1+finiteReferenceGraphProjection 1 2] j

private theorem oldProjection_on_axialRow (r n : ℤ) (u : formGraph 0) :
    finiteReferenceGraphProjection 1 r (axialProjection n u) =
      if finiteReferenceLabel 1 n = r then axialProjection n u else 0 := by
  by_cases h : finiteReferenceLabel 1 n = r
  · rw [ite_eq_left h,← h,finiteReferenceGraphProjection_axialProjection_same]
  · rw [ite_eq_right h,finiteReferenceGraphProjection_axialProjection_commute,
      finiteReferenceGraphProjection_axialProjection_other 1 h]

set_option maxHeartbeats 1600000 in
theorem sourceReferenceProjection_on_axialRow (j : Fin 4) (n : ℤ) (u : formGraph 0) :
    sourceReferenceProjection j (axialProjection n u) =
      if sourceReferenceGroup n = j then axialProjection n u else 0 := by
  have h₀ : finiteReferenceLabel 1 n = -2 ↔ n ≤ -2 := by
    unfold finiteReferenceLabel
    omega
  have h₁ : finiteReferenceLabel 1 n = -1 ↔ n = -1 := by
    unfold finiteReferenceLabel
    omega
  have h₂ : finiteReferenceLabel 1 n = 0 ↔ n = 0 := by
    unfold finiteReferenceLabel
    omega
  have h₃ : finiteReferenceLabel 1 n = 1 ↔ n = 1 := by
    unfold finiteReferenceLabel
    omega
  have h₄ : finiteReferenceLabel 1 n = 2 ↔ 2 ≤ n := by
    unfold finiteReferenceLabel
    omega
  have hg₀ : sourceReferenceGroup n = 0 ↔ n ≤ -2 := by
    unfold sourceReferenceGroup
    split_ifs <;> simp_all
  have hg₁ : sourceReferenceGroup n = 1 ↔ n = -1 := by
    unfold sourceReferenceGroup
    split_ifs <;> simp_all
  have hg₂ : sourceReferenceGroup n = 2 ↔ n = 0 := by
    unfold sourceReferenceGroup
    split_ifs <;> simp_all
  have hg₃ : sourceReferenceGroup n = 3 ↔ 1 ≤ n := by
    unfold sourceReferenceGroup
    split_ifs <;> simp_all <;> omega
  fin_cases j
  · change finiteReferenceGraphProjection 1 (-2) (axialProjection n u) =
      if sourceReferenceGroup n = 0 then axialProjection n u else 0
    simp only [oldProjection_on_axialRow,h₀,hg₀]
  · change finiteReferenceGraphProjection 1 (-1) (axialProjection n u) =
      if sourceReferenceGroup n = 1 then axialProjection n u else 0
    simp only [oldProjection_on_axialRow,h₁,hg₁]
  · change finiteReferenceGraphProjection 1 0 (axialProjection n u) =
      if sourceReferenceGroup n = 2 then axialProjection n u else 0
    simp only [oldProjection_on_axialRow,h₂,hg₂]
  · change finiteReferenceGraphProjection 1 1 (axialProjection n u) +
      finiteReferenceGraphProjection 1 2 (axialProjection n u) =
        if sourceReferenceGroup n = 3 then axialProjection n u else 0
    simp only [oldProjection_on_axialRow,h₃,h₄,hg₃]
    split_ifs <;> first | omega | (simp only [add_zero,zero_add])

def sourceReferenceCompression (T : formGraph 0 →L[ℂ] formGraph 0) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  ∑ j : Fin 4, (sourceReferenceProjection j).adjoint.comp (T.comp (sourceReferenceProjection j))

theorem sourceReferenceCompression_inner_rows (T : formGraph 0 →L[ℂ] formGraph 0)
    (r m : ℤ) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (sourceReferenceCompression T (axialProjection m u)) =
      if sourceReferenceGroup r = sourceReferenceGroup m then
        inner ℂ (axialProjection r v) (T (axialProjection m u)) else 0 := by
  unfold sourceReferenceCompression
  simp only [sum_apply,inner_sum,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    sourceReferenceProjection_on_axialRow]
  rw [Finset.sum_eq_single (sourceReferenceGroup r)]
  · simp only [ite_true]
    by_cases h : sourceReferenceGroup r = sourceReferenceGroup m
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero,inner_zero_right]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),inner_zero_left]
  · simp

private def sourceShift : ℂ := (Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I
private def sourceTransverse (β : Fin 2 → ℝ) : TransversePhase := fun j => 2*Real.pi*β j
private def sourceTransverseMatrix (_ : TransverseCell) : Fin 2 → Fin 2 → ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

private theorem sourceTransverseMatrix_symmetric (y : TransverseCell) (i j : Fin 2) :
    sourceTransverseMatrix y i j = sourceTransverseMatrix y j i := by
  simp only [sourceTransverseMatrix,Matrix.one_apply,eq_comm (a := i) (b := j)]

private theorem comparisonPhase_eq_alignedShift (β : Fin 2 → ℝ) :
    comparisonPhase β =
      alignedShift (linkedPhase (sourceTransverse β) 0 0) (linkedDirection 0) sourceShift := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [comparisonPhase,alignedShift,linkedPhase,linkedDirection,sourceShift]
  · have h (i : Fin 2) : comparisonPhase β i.succ = (sourceTransverse β i : ℂ) := by
      fin_cases i <;> rfl
    rw [h]
    simp [alignedShift,linkedPhase,linkedDirection]

/-- The bounded hop for a distinct pair on the normalized fixed field.
Its physical multiplier is the actual α, with the scale 4π² removed. -/
def normalizedReferenceHop (r m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  ((physicalScale:ℂ)⁻¹) • finiteAxialHop alpha rawSign_alpha_continuous sourceShift r m

private theorem complexPencil_field_congr {A B : Field} (h : A = B)
    (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) (z : Fin 3 → ℂ) :
    complexFormPencil A hA E z = complexFormPencil B hB E z := by
  subst B
  rfl

theorem normalizedPencil_offDiagonal_rows (e : ℝ) (β : Fin 2 → ℝ)
    {r m : ℤ} (hrm : r ≠ m) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (normalizedPencil e β (axialProjection m u)) =
      inner ℂ (formGraphValue 0 v) (normalizedReferenceHop r m (formGraphValue 0 u)) := by
  have hField : tensor.field = stationaryField alpha sourceTransverseMatrix 0 :=
    rawSign_tensor_stationary
  have hA : BoundedField (stationaryField alpha sourceTransverseMatrix 0) :=
    hField ▸ tensor.boundedField
  have hB : BoundedField (stationaryField 0 sourceTransverseMatrix 0) :=
    continuous_boundedField (stationaryField_continuous 0 sourceTransverseMatrix 0
      continuous_const (fun _ _ => continuous_const))
  have h := stationaryField_linkedPencil_pair_eq_finiteAxialHop alpha rawSign_alpha_continuous
    sourceTransverseMatrix sourceTransverseMatrix_symmetric (sourceTransverse β) 0 hA hB
    (physicalScale*e) sourceShift hrm v u
  dsimp only at h
  unfold normalizedPencil normalizedReferenceHop
  simp only [smul_apply,inner_smul_right]
  rw [comparisonPhase_eq_alignedShift,
    complexPencil_field_congr hField tensor.boundedField hA]
  let vg := axialProjection r v
  let ug := complexFormPencil (stationaryField alpha sourceTransverseMatrix 0) hA
    (physicalScale*e)
    (alignedShift (linkedPhase (sourceTransverse β) 0 0) (linkedDirection 0) sourceShift)
    (axialProjection m u)
  have hMul : inner ℂ vg (((physicalScale:ℂ)⁻¹) • ug) =
      ((physicalScale:ℂ)⁻¹) * inner ℂ vg ug := by
    change inner ℂ vg.1 (((physicalScale:ℂ)⁻¹) • ug.1) =
      ((physicalScale:ℂ)⁻¹) * inner ℂ vg.1 ug.1
    rw [inner_smul_right]
  change inner ℂ vg (((physicalScale:ℂ)⁻¹) • ug) = _
  rw [hMul]
  exact congrArg (fun a : ℂ => ((physicalScale:ℂ)⁻¹)*a) h

end PeriodicAcoustic.Class56
