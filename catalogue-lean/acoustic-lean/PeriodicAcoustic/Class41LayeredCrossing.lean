import PeriodicAcoustic.Class40IrrationalWeakCrossing
import PeriodicAcoustic.Class39OpticalFixedPotential
import PeriodicAcoustic.Class39OpticalMultiplier

/-! The exact omitted axial bridge for a fixed transverse reference
profile. The profile remains on each central diagonal row and its
multiplier has zero entries between distinct rows. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class31 Class37 Class38 Class39 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem graphReferenceProjection_on_row (N : ℕ) (i r : ℤ) (u : formGraph 0) :
    finiteReferenceGraphProjection N i (axialProjection r u) =
      if finiteReferenceLabel N r = i then axialProjection r u else 0 := by
  by_cases h : finiteReferenceLabel N r = i
  · rw [ite_eq_left h,← h,finiteReferenceGraphProjection_axialProjection_same]
  · rw [ite_eq_right h,finiteReferenceGraphProjection_axialProjection_commute,
      finiteReferenceGraphProjection_axialProjection_other N h]

private theorem halfShiftReferencePencil_inner_rows
    (N : ℕ) (Tout Tin : formGraph 0 →L[ℂ] formGraph 0) (r m : ℤ) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (halfShiftReferencePencil N Tout Tin (axialProjection m u)) =
      if finiteReferenceLabel N r = finiteReferenceLabel N m then
        inner ℂ (axialProjection r v)
          (halfShiftReferenceBlockPencil N Tout Tin (finiteReferenceLabel N r) (axialProjection m u))
      else 0 := by
  classical
  rw [halfShiftReferencePencil_inner]
  let i : HalfShiftReferenceBlock N := ⟨finiteReferenceLabel N r,finiteReferenceLabel_mem_all N r⟩
  rw [Finset.sum_eq_single i]
  · simp only [graphReferenceProjection_on_row,i,ite_true]
    by_cases h : finiteReferenceLabel N r = finiteReferenceLabel N m
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero,inner_zero_right]
  · intro j _ hj
    rw [graphReferenceProjection_on_row,ite_eq_right (fun h => hj (Subtype.ext h.symm)),inner_zero_left]
  · simp

private theorem halfShiftPencil_inner_rows
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E τ : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (r m : ℤ) (v u : formGraph 0) :
    let z := (Real.pi : ℂ) + (τ : ℂ)*Complex.I
    let f := formGraphValue 0 (axialProjection r v)
    let g := formGraphValue 0 (axialProjection m u)
    inner ℂ (axialProjection r v)
      (complexPencilWithPotential (stationaryField α G 0) hA E W (halfShiftPhase b τ)
        (axialProjection m u)) =
      inner ℂ (axialProjection r v)
        (formPencil (stationaryField 0 G 0) hB E (linkedPhase b 0 0) (axialProjection m u)) +
      (class39ShiftedAxialMomentum z r * class39ShiftedAxialMomentum z m) *
        inner ℂ f (axialProfileMultiplier α hα g) + inner ℂ f (W g) := by
  dsimp only
  rw [inner_complexPencilWithPotential,halfShiftPhase,
    stationaryField_linkedPencil_axial_split α hα G hG b 0 hA hB E,
    axialShiftedMomentum_axialProjection,axialShiftedMomentum_axialProjection,
    map_smul,inner_smul_left,inner_smul_right]
  simp only [class39ShiftedAxialMomentum,map_add,Complex.conj_ofReal,Complex.conj_conj]
  ring

private theorem commuting_inner_distinct_rows
    (W : CellL2 →L[ℂ] CellL2)
    (hW : ∀ r f, axialL2Projection r (W f) = W (axialL2Projection r f))
    {r m : ℤ} (hrm : r ≠ m) (v u : formGraph 0) :
    inner ℂ (formGraphValue 0 (axialProjection r v)) (W (formGraphValue 0 (axialProjection m u))) = 0 := by
  rw [axialProjection_value,axialProjection_value,axialL2Projection_inner,hW,
    axialL2Projection_orthogonal hrm,map_zero,inner_zero_right]

set_option maxHeartbeats 1400000 in
/-- The layered half-shift reference restores the actual pencil by
adding only the crossing of the varying profile and the bounded
omitted part of the reference scalar correction. -/
theorem layeredHalfShiftPhysicalCrossing
    (N : ℕ) (αref d : Cell → ℝ) (hαref : Continuous αref) (hd : Continuous d)
    (htrans : TransverseFunction αref)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField (fun x => αref x+d x) G 0))
    (hAref : BoundedField (stationaryField αref G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E τ : ℝ)
    (W₀ U V : CellL2 →L[ℂ] CellL2)
    (hV : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f))
    (hSum : Summable (omittedAxialLag N (class39OmittedBlocks
      ((Real.pi : ℂ) + (τ : ℂ)*Complex.I) (axialProfileMultiplier d hd) U))) :
    let Tout := complexPencilWithPotential (stationaryField (fun x => αref x+d x) G 0)
      hA E ((W₀+U)+V) (halfShiftPhase b τ)
    let Tin := complexPencilWithPotential (stationaryField αref G 0) hAref E V (halfShiftPhase b τ)
    let K := omittedAxialOperator N (class39OmittedBlocks
      ((Real.pi : ℂ) + (τ : ℂ)*Complex.I) (axialProfileMultiplier d hd) U)
    let Q₀ := omittedReferencePotential N W₀
    Tout = halfShiftReferencePencil N Tout Tin +
      (formGraphValue 0).adjoint.comp ((K+Q₀).comp (formGraphValue 0)) := by
  dsimp only
  apply graphOperator_eq_of_axialRowPairings
  intro r m v u
  simp only [add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rw [omittedAxialOperator_single_row_pairing _ _ hSum
    (axialProjection_supported r v) (axialProjection_supported m u),
    omittedReferencePotential_single_row_pairing _ _
      (axialProjection_supported r v) (axialProjection_supported m u),
    halfShiftReferencePencil_inner_rows]
  have hlabel := finiteReferenceLabel_eq_iff_diag_or_sameTail N r m
  by_cases hpos : (N:ℤ) < r ∧ (N:ℤ) < m
  · have hn : ¬ IsOmittedAxialPair N r m := fun h => h.1 hpos
    rw [ite_eq_right hn,ite_eq_right hn,ite_eq_left (hlabel.mpr (Or.inr (Or.inl hpos))),
      (finiteReferenceLabel_eq_posTail_iff N r).mpr hpos.1,halfShiftReferenceBlockPencil,
      ite_eq_right (by rw [abs_le]; omega),add_zero,add_zero]
  by_cases hneg : r < -(N:ℤ) ∧ m < -(N:ℤ)
  · have hn : ¬ IsOmittedAxialPair N r m := fun h => h.2 hneg
    rw [ite_eq_right hn,ite_eq_right hn,ite_eq_left (hlabel.mpr (Or.inr (Or.inr hneg))),
      (finiteReferenceLabel_eq_negTail_iff N r).mpr hneg.1,halfShiftReferenceBlockPencil,
      ite_eq_right (by rw [abs_le]; omega),add_zero,add_zero]
  have ho : IsOmittedAxialPair N r m := ⟨hpos,hneg⟩
  rw [ite_eq_left ho,ite_eq_left ho]
  by_cases hrm : r = m
  · have hc : -(N:ℤ) ≤ r ∧ r ≤ (N:ℤ) := by omega
    have hlabelr := (finiteReferenceLabel_eq_iff_of_central hc).mpr rfl
    rw [ite_eq_left (hlabel.mpr (Or.inl hrm)),hlabelr,halfShiftReferenceBlockPencil,
      ite_eq_left (abs_le.mpr hc),
      halfShiftPencil_inner_rows (fun x => αref x+d x) (hαref.add hd) G hG b hA hB E τ ((W₀+U)+V),
      halfShiftPencil_inner_rows αref hαref G hG b hAref hB E τ V,
      axialProfileMultiplier_add αref d hαref hd (hαref.add hd)]
    simp only [class39OmittedBlocks,add_apply,inner_add_right,smul_apply,inner_smul_right]
    ring
  · rw [ite_eq_right ((finiteReferenceLabel_ne_iff_distinct_omitted N r m).mpr ⟨hrm,ho⟩),
      halfShiftPencil_inner_rows (fun x => αref x+d x) (hαref.add hd) G hG b hA hB E τ ((W₀+U)+V),
      transverseReference_pairing_eq_zero_of_disjoint_axialSupport G 0 hB E (linkedPhase b 0 0)
        (Set.disjoint_singleton.mpr hrm) (axialProjection_supported r v) (axialProjection_supported m u),
      axialProfileMultiplier_add αref d hαref hd (hαref.add hd)]
    have hRef (l : ℤ) (f : CellL2) :
        axialL2Projection l (axialProfileMultiplier αref hαref f) =
          axialProfileMultiplier αref hαref (axialL2Projection l f) :=
      transversePotential_commutes_axial αref (continuous_boundedPotential hαref) htrans l f
    simp only [class39OmittedBlocks,add_apply,inner_add_right,smul_apply,inner_smul_right,
      commuting_inner_distinct_rows _ hRef hrm v u,commuting_inner_distinct_rows _ hV hrm v u]
    ring

end PeriodicAcoustic.Class41
