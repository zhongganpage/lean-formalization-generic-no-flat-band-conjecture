import PeriodicAcoustic.Class40IrrationalReferenceSigns
import PeriodicAcoustic.Class39WeakCrossing
import PeriodicAcoustic.Class37AxialBandDensity
import PeriodicAcoustic.Class38FiniteHopOperator

/-! In the imaginary linked reference, the true central diagonal is
retained together with both actual same-sign tails. Only distinct
axial labels crossing reference blocks are omitted. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class40

open Class31 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A distinct ordered pair carries both physical complex momenta; the
diagonal has already been retained in the reference. -/
def distinctAxialHopBlocks (z : ℂ) (A : CellL2 →L[ℂ] CellL2) : AxialBlockFamily :=
  fun r m => if r = m then 0 else axialHopMomentum z r m • A

/-- The clipped labels agree precisely for an equal label or a common tail. -/
theorem finiteReferenceLabel_eq_iff_diag_or_sameTail (N : ℕ) (r m : ℤ) :
    finiteReferenceLabel N r = finiteReferenceLabel N m ↔
      r = m ∨ ((N:ℤ) < r ∧ (N:ℤ) < m) ∨ (r < -(N:ℤ) ∧ m < -(N:ℤ)) := by
  by_cases hp : (N:ℤ) < r
  · rw [(finiteReferenceLabel_eq_posTail_iff N r).mpr hp,eq_comm,
      finiteReferenceLabel_eq_posTail_iff]
    omega
  by_cases hn : r < -(N:ℤ)
  · rw [(finiteReferenceLabel_eq_negTail_iff N r).mpr hn,eq_comm,
      finiteReferenceLabel_eq_negTail_iff]
    omega
  have hc : -(N:ℤ) ≤ r ∧ r ≤ (N:ℤ) := by omega
  rw [(finiteReferenceLabel_eq_iff_of_central hc).mpr rfl,eq_comm,
    finiteReferenceLabel_eq_iff_of_central hc]
  omega

theorem finiteReferenceLabel_ne_iff_distinct_omitted (N : ℕ) (r m : ℤ) :
    finiteReferenceLabel N r ≠ finiteReferenceLabel N m ↔ r ≠ m ∧ IsOmittedAxialPair N r m := by
  rw [ne_eq,finiteReferenceLabel_eq_iff_diag_or_sameTail,IsOmittedAxialPair]
  tauto

private theorem graphReferenceProjection_on_row (N : ℕ) (i r : ℤ) (u : formGraph 0) :
    finiteReferenceGraphProjection N i (axialProjection r u) =
      if finiteReferenceLabel N r = i then axialProjection r u else 0 := by
  by_cases h : finiteReferenceLabel N r = i
  · rw [ite_eq_left h,← h,finiteReferenceGraphProjection_axialProjection_same]
  · rw [ite_eq_right h,finiteReferenceGraphProjection_axialProjection_commute,
      finiteReferenceGraphProjection_axialProjection_other N h]

private theorem halfShiftReferencePencil_same_inner_rows
    (N : ℕ) (T : formGraph 0 →L[ℂ] formGraph 0) (r m : ℤ) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (halfShiftReferencePencil N T T (axialProjection m u)) =
      if finiteReferenceLabel N r = finiteReferenceLabel N m then
        inner ℂ (axialProjection r v) (T (axialProjection m u))
      else 0 := by
  classical
  rw [halfShiftReferencePencil_inner]
  let i : HalfShiftReferenceBlock N := ⟨finiteReferenceLabel N r,finiteReferenceLabel_mem_all N r⟩
  rw [Finset.sum_eq_single i]
  · simp only [halfShiftReferenceBlockPencil_same,graphReferenceProjection_on_row,i,ite_true]
    by_cases h : finiteReferenceLabel N r = finiteReferenceLabel N m
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero,inner_zero_right]
  · intro k _ hk
    rw [graphReferenceProjection_on_row,ite_eq_right (fun h => hk (Subtype.ext h.symm)),inner_zero_left]
  · simp

private theorem transversePotential_inner_distinctRows
    (V : CellL2 →L[ℂ] CellL2)
    (hV : ∀ r f, axialL2Projection r (V f) = V (axialL2Projection r f))
    {r m : ℤ} (h : r ≠ m) (v u : formGraph 0) :
    inner ℂ (formGraphValue 0 (axialProjection r v)) (V (formGraphValue 0 (axialProjection m u))) = 0 := by
  rw [axialProjection_value,axialProjection_value,axialL2Projection_inner,hV,
    axialL2Projection_orthogonal h,map_zero,inner_zero_right]

private theorem imaginaryLinkedPencil_inner_distinctRows
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (V : CellL2 →L[ℂ] CellL2)
    (hV : ∀ r f, axialL2Projection r (V f) = V (axialL2Projection r f))
    (E τ : ℝ) {r m : ℤ} (hrm : r ≠ m) (v u : formGraph 0) :
    let T := imaginaryLinkedPencil α G b c hA V E τ
    let f := formGraphValue 0 (axialProjection r v)
    let g := formGraphValue 0 (axialProjection m u)
    inner ℂ (axialProjection r v) (T (axialProjection m u)) =
      inner ℂ f (distinctAxialHopBlocks ((τ:ℂ)*Complex.I) (axialProfileMultiplier α hα) r m g) := by
  dsimp only [imaginaryLinkedPencil,imaginaryLinkedPhase]
  rw [inner_complexPencilWithPotential,stationaryField_linkedPencil_axial_split α hα G hG b c hA hB,
    transverseReference_pairing_eq_zero_of_disjoint_axialSupport G c hB E (linkedPhase b c 0)
      (Set.disjoint_singleton.mpr hrm) (axialProjection_supported r v) (axialProjection_supported m u),
    transversePotential_inner_distinctRows V hV hrm v u,zero_add,add_zero,
    axialShiftedMomentum_axialProjection,axialShiftedMomentum_axialProjection,
    map_smul,inner_smul_left,inner_smul_right]
  simp only [distinctAxialHopBlocks,ite_eq_right hrm,smul_apply,inner_smul_right,
    axialHopMomentum,map_add,Complex.conj_ofReal,Complex.conj_conj]
  ring

/-- The finite axial bands are dense, so equality on every ordered
axial row pair gives equality on the entire form graph. -/
theorem graphOperator_eq_of_axialRowPairings
    (T R : formGraph 0 →L[ℂ] formGraph 0)
    (h : ∀ r m (v u : formGraph 0), inner ℂ (axialProjection r v) (T (axialProjection m u)) =
      inner ℂ (axialProjection r v) (R (axialProjection m u))) : T = R := by
  have hpair (v u : formGraph 0) : inner ℂ v (T u) = inner ℂ v (R u) := by
    have hK (K : ℕ) : inner ℂ (axialBandGraphProjection K v) (T (axialBandGraphProjection K u)) =
        inner ℂ (axialBandGraphProjection K v) (R (axialBandGraphProjection K u)) := by
      simp only [axialBandGraphProjection,sum_apply,map_sum,inner_sum,sum_inner,h]
    have hT := (tendsto_axialBandGraphProjection v).inner (𝕜 := ℂ)
      (T.continuous.continuousAt.tendsto.comp (tendsto_axialBandGraphProjection u))
    have hR := (tendsto_axialBandGraphProjection v).inner (𝕜 := ℂ)
      (R.continuous.continuousAt.tendsto.comp (tendsto_axialBandGraphProjection u))
    exact tendsto_nhds_unique hT (hR.congr fun K => (hK K).symm)
  ext1 u
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,hpair,sub_self]

/-- Restore the exact off-diagonal bridge on the full physical form
graph. The identity uses every axial row, including the true zero row. -/
theorem imaginaryLinkedPencil_eq_reference_add_distinct_crossing
    (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (V : CellL2 →L[ℂ] CellL2)
    (hV : ∀ r f, axialL2Projection r (V f) = V (axialL2Projection r f))
    (E τ : ℝ) (hSum : Summable (omittedAxialLag N
      (distinctAxialHopBlocks ((τ:ℂ)*Complex.I) (axialProfileMultiplier α hα)))) :
    let T := imaginaryLinkedPencil α G b c hA V E τ
    let K := omittedAxialOperator N (distinctAxialHopBlocks ((τ:ℂ)*Complex.I) (axialProfileMultiplier α hα))
    T = halfShiftReferencePencil N T T +
      (formGraphValue 0).adjoint.comp (K.comp (formGraphValue 0)) := by
  dsimp only
  apply graphOperator_eq_of_axialRowPairings
  intro r m v u
  simp only [add_apply,inner_add_right,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rw [halfShiftReferencePencil_same_inner_rows,
    omittedAxialOperator_single_row_pairing _ _ hSum (axialProjection_supported r v) (axialProjection_supported m u)]
  by_cases h : finiteReferenceLabel N r = finiteReferenceLabel N m
  · rw [ite_eq_left h]
    by_cases hrm : r = m
    · simp only [distinctAxialHopBlocks,ite_eq_left hrm,zero_apply,inner_zero_right,ite_self,add_zero]
    · have hn : ¬ IsOmittedAxialPair N r m := fun ho =>
        (finiteReferenceLabel_ne_iff_distinct_omitted N r m).mpr ⟨hrm,ho⟩ h
      rw [ite_eq_right hn,add_zero]
  · obtain ⟨hrm,ho⟩ := (finiteReferenceLabel_ne_iff_distinct_omitted N r m).mp h
    rw [ite_eq_right h,ite_eq_left ho,zero_add]
    exact imaginaryLinkedPencil_inner_distinctRows α hα G hG b c hA hB V hV E τ hrm v u

end PeriodicAcoustic.Class40
