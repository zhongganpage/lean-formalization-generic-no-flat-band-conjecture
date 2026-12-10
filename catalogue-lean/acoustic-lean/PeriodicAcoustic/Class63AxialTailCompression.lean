import PeriodicAcoustic.Class63OneSideTrace
import PeriodicAcoustic.Class63BoundaryTraceMass

/-! The literal exterior compression separates the negative and positive
axial sides. Their signed trace bounds add on the physical graph. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class37 Class38 Class39 Class40 Class56

attribute [local instance] circleHaarMeasureSpace

local instance (positive : Bool) (r : ℤ) : Decidable (r ∈ axialExteriorSide positive) := by
  cases positive
  · change Decidable (r ≤ (-3:ℤ)); infer_instance
  · change Decidable ((2:ℤ) ≤ r); infer_instance

def axialExteriorHalfProjection (positive : Bool) : GraphMap :=
  (sourceReferenceProjection (if positive then 3 else 0)).comp exteriorGraphProjection

private theorem exteriorHalf_mem_iff (positive : Bool) (r : ℤ) :
    (r ∉ coreAxialRows ∧ sourceReferenceGroup r = (if positive then 3 else 0)) ↔ r ∈ axialExteriorSide positive := by
  cases positive <;> simp [axialExteriorSide,mem_coreAxialRows,sourceReferenceGroup] <;>
    split_ifs <;> simp_all <;> omega

theorem coreGraphProjection_coeff (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (coreGraphProjection u)) n =
      if n 0 ∈ coreAxialRows then mFourierCoeff (formGraphValue 0 u) n else 0 := by
  rw [coreGraphProjection,sum_apply,map_sum,← coefficientCLM_apply n,map_sum]
  simp [coefficientCLM_apply,axialProjection_value_coeff]

theorem exteriorGraphProjection_coeff (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (exteriorGraphProjection u)) n =
      if n 0 ∈ coreAxialRows then 0 else mFourierCoeff (formGraphValue 0 u) n := by
  rw [exteriorGraphProjection,sub_apply,one_apply_eq_self,map_sub,← coefficientCLM_apply n,map_sub]
  by_cases hn : n 0 ∈ coreAxialRows <;> simp [coefficientCLM_apply,coreGraphProjection_coeff,hn]

theorem axialExteriorHalfProjection_coeff (positive : Bool) (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (axialExteriorHalfProjection positive u)) n =
      if n 0 ∈ axialExteriorSide positive then mFourierCoeff (formGraphValue 0 u) n else 0 := by
  simp only [axialExteriorHalfProjection,ContinuousLinearMap.comp_apply,sourceReferenceProjection_coeff,
    exteriorGraphProjection_coeff,← exteriorHalf_mem_iff]
  by_cases h : n 0 ∈ coreAxialRows <;> simp [h]

theorem axialExteriorHalfProjection_support (positive : Bool) (u : formGraph 0) :
    AxialL2SupportedOn (axialExteriorSide positive) (formGraphValue 0 (axialExteriorHalfProjection positive u)) := by
  intro n hn
  rw [axialExteriorHalfProjection_coeff,ite_eq_right hn]

theorem axialExteriorHalfProjection_on_row (positive : Bool) (r : ℤ) (u : formGraph 0) :
    axialExteriorHalfProjection positive (axialProjection r u) =
      if r ∈ axialExteriorSide positive then axialProjection r u else 0 := by
  simp only [axialExteriorHalfProjection,ContinuousLinearMap.comp_apply,exteriorGraphProjection_on_row,
    ← exteriorHalf_mem_iff]
  by_cases hr : r ∈ coreAxialRows <;> simp [hr,sourceReferenceProjection_on_axialRow]

theorem axialExteriorHalfProjection_value_row (positive : Bool) (r : ℤ) (u : formGraph 0)
    (hr : r ∈ axialExteriorSide positive) :
    axialL2Projection r (formGraphValue 0 (axialExteriorHalfProjection positive u)) =
      axialL2Projection r (formGraphValue 0 u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  by_cases hn : n 0 = r <;> simp [mFourierBasis_repr,axialL2Projection_coeff,axialExteriorHalfProjection_coeff,hn,hr]

private theorem halfProjection_sign (positive : Bool) (u : formGraph 0) :
    axialExteriorHalfProjection positive (sourceReferenceSign u) =
      if positive then axialExteriorHalfProjection positive u else -axialExteriorHalfProjection positive u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [axialExteriorHalfProjection_coeff,sourceReferenceSign_coeff]
  cases positive with
  | true =>
    simp only [ite_true,axialExteriorHalfProjection_coeff]
    by_cases hn : n 0 ∈ axialExteriorSide true
    · have h : ¬ n 0 < 0 := by change (2:ℤ) ≤ n 0 at hn; omega
      simp [hn,h]
    · simp [hn]
  | false =>
    simp only [Bool.false_eq_true,ite_false,map_neg,← coefficientCLM_apply n]
    simp only [coefficientCLM_apply,axialExteriorHalfProjection_coeff]
    by_cases hn : n 0 ∈ axialExteriorSide false
    · have h : n 0 < 0 := by change n 0 ≤ (-3:ℤ) at hn; omega
      simp [hn,h]
    · simp [hn]

theorem exteriorProjection_adjoint : exteriorGraphProjection.adjoint = exteriorGraphProjection := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (exteriorGraphProjection u) v = inner ℂ u (exteriorGraphProjection v)
  simp only [exteriorGraphProjection,coreGraphProjection,sub_apply,one_apply_eq_self,inner_sub_left,inner_sub_right,
    sum_apply,inner_sum,sum_inner,axialProjection_inner]

private theorem exteriorSide_iff_of_not_core (r : ℤ) (hr : r ∉ coreAxialRows) :
    (r ∈ axialExteriorSide false ↔ r < 0) ∧ (r ∈ axialExteriorSide true ↔ ¬ r < 0) := by
  rw [mem_coreAxialRows] at hr
  change (r ≤ -3 ↔ r < 0) ∧ (2 ≤ r ↔ ¬ r < 0)
  omega

set_option maxHeartbeats 1500000 in
theorem exteriorGraphBlock_eq_twoSides (e : ℝ) (β : Fin 2 → ℝ) :
    let T := normalizedPencil e β
    let Pneg := axialExteriorHalfProjection false
    let Ppos := axialExteriorHalfProjection true
    exteriorGraphBlock T = Pneg.adjoint.comp (T.comp Pneg)+Ppos.adjoint.comp (T.comp Ppos) := by
  let T := normalizedPencil e β
  let Pneg := axialExteriorHalfProjection false
  let Ppos := axialExteriorHalfProjection true
  suffices h : exteriorGraphProjection.adjoint.comp (T.comp exteriorGraphProjection) =
      Pneg.adjoint.comp (T.comp Pneg)+Ppos.adjoint.comp (T.comp Ppos) by
    change exteriorGraphBlock T = _
    simpa only [exteriorGraphBlock,exteriorProjection_adjoint] using h
  change _ = (axialExteriorHalfProjection false).adjoint.comp (T.comp (axialExteriorHalfProjection false))+
    (axialExteriorHalfProjection true).adjoint.comp (T.comp (axialExteriorHalfProjection true))
  apply graphOperator_eq_of_axialRowPairings
  intro r m v u
  simp only [add_apply,inner_add_right,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    exteriorGraphProjection_on_row,axialExteriorHalfProjection_on_row]
  by_cases hr : r ∈ coreAxialRows
  · have h₀ : r ∉ axialExteriorSide false := fun h => ((exteriorHalf_mem_iff false r).mpr h).1 hr
    have h₁ : r ∉ axialExteriorSide true := fun h => ((exteriorHalf_mem_iff true r).mpr h).1 hr
    simp [hr,h₀,h₁]
  by_cases hm : m ∈ coreAxialRows
  · have h₀ : m ∉ axialExteriorSide false := fun h => ((exteriorHalf_mem_iff false m).mpr h).1 hm
    have h₁ : m ∉ axialExteriorSide true := fun h => ((exteriorHalf_mem_iff true m).mpr h).1 hm
    simp [hm,h₀,h₁]
  obtain ⟨hr₀,hr₁⟩ := exteriorSide_iff_of_not_core r hr
  obtain ⟨hm₀,hm₁⟩ := exteriorSide_iff_of_not_core m hm
  simp only [hr,hm,hr₀,hr₁,hm₀,hm₁,ite_false]
  by_cases hR : r < 0 <;> by_cases hM : m < 0 <;> simp [hR,hM]
  all_goals
    change inner ℂ (axialProjection r v) (normalizedPencil e β (axialProjection m u)) = 0
    rw [normalizedPencil_offDiagonal_rows e β (by omega),normalizedReferenceHop_zero_largeLag r m]
    · simp
    · rw [mem_coreAxialRows] at hr hm
      by_contra! h
      have hab := abs_le.mp h
      omega

private theorem projectionSign (r : ℤ) (u : formGraph 0) :
    axialProjection r (sourceReferenceSign u) = if r < 0 then -axialProjection r u else axialProjection r u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [axialProjection_value_coeff,sourceReferenceSign_coeff]
  by_cases hr : r < 0
  · simp only [ite_eq_left hr,map_neg,← coefficientCLM_apply n]
    simp only [coefficientCLM_apply,axialProjection_value_coeff]
    by_cases hn : n 0 = r <;> simp [hn,hr]
  · rw [ite_eq_right hr,axialProjection_value_coeff]
    by_cases hn : n 0 = r <;> simp [hn,hr]

private theorem core_signed_im_zero (u : formGraph 0) :
    (inner ℂ (sourceReferenceSign u) (coreGraphProjection u)).im = 0 := by
  rw [coreGraphProjection,sum_apply,inner_sum,← Complex.imCLM_apply,map_sum]
  apply Finset.sum_eq_zero
  intro r _
  have h := axialProjection_inner 0 r (sourceReferenceSign u) (axialProjection r u)
  rw [axialProjection_idempotent] at h
  rw [Complex.imCLM_apply,← h,projectionSign]
  by_cases hr : r < 0 <;> simp [hr,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

theorem exteriorGraphReference_signed_im (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0) :
    let n := axialExteriorHalfProjection false u
    let p := axialExteriorHalfProjection true u
    (inner ℂ (sourceReferenceSign u) (exteriorGraphReference (normalizedPencil e β) u)).im =
      -(inner ℂ n (normalizedPencil e β n)).im+(inner ℂ p (normalizedPencil e β p)).im := by
  simp only [exteriorGraphReference,exteriorGraphBlock_eq_twoSides,add_apply,inner_add_right,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,halfProjection_sign,
    Bool.false_eq_true,ite_true,ite_false,inner_neg_left,Complex.add_im,Complex.neg_im,core_signed_im_zero,add_zero]

theorem exteriorGraphReference_trace (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0) :
    ‖graphTailTrace u‖^2 ≤
      (inner ℂ (sourceReferenceSign u) (exteriorGraphReference (normalizedPencil e β) u)).im := by
  rw [norm_sq_graphTailTrace,exteriorGraphReference_signed_im]
  have hn := normalizedPencil_axialSide_trace e β false (axialExteriorHalfProjection false u)
    (axialExteriorHalfProjection_support false u)
  have hp := normalizedPencil_axialSide_trace e β true (axialExteriorHalfProjection true u)
    (axialExteriorHalfProjection_support true u)
  have hRow (b : Bool) (d : ℕ) : physicalTailChain b d (axialExteriorHalfProjection b u) 0 =
      axialL2Projection (tailChainLabel b d 0) (formGraphValue 0 u) :=
    axialExteriorHalfProjection_value_row b _ _ (tailChainLabel_mem_axialExteriorSide b d 0)
  rw [hRow,hRow] at hn hp
  change (67/50:ℝ)*referenceRowMass (-3) u+(39/20:ℝ)*referenceRowMass (-4) u ≤
    -1*(inner ℂ (axialExteriorHalfProjection false u) _).im at hn
  change (67/50:ℝ)*referenceRowMass 2 u+(39/20:ℝ)*referenceRowMass 3 u ≤
    1*(inner ℂ (axialExteriorHalfProjection true u) _).im at hp
  linarith only [hn,hp]

end PeriodicAcoustic.Class63
