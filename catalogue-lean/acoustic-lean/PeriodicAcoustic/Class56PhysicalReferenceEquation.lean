import PeriodicAcoustic.Class56ReferenceRowOperatorIdentity

/-! Exact retained physical row equations and all required finite trace
localizations at both conjugate axial heights. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

theorem sixRowLabel_mem (i : Fin 6) : sixRowLabel i ∈ crossingReferenceRows := by
  rw [← sixRowLabel_image]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem tenRowLabel_mem (i : Fin 10) : tenRowLabel i ∈ tenReferenceRows := by
  rw [← tenRowLabel_image]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem physicalRowMatrix_trace_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℤ) (m : κ → ℤ) (J : Finset ℤ) (hJ : ∀ i, r i ∈ J)
    (B : ι → κ → CellL2 →L[ℂ] CellL2) :
    (finiteAxialTrace J).comp (physicalRowMatrix r m B) = physicalRowMatrix r m B := by
  rw [physicalRowMatrix_eq_sum]
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply,sum_apply,map_sum,
    finiteAxialTrace_axialL2Projection,hJ,ite_true]

theorem physicalRowMatrix_trace_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℤ) (m : κ → ℤ) (J : Finset ℤ) (hJ : ∀ j, m j ∈ J)
    (B : ι → κ → CellL2 →L[ℂ] CellL2) :
    (physicalRowMatrix r m B).comp (finiteAxialTrace J) = physicalRowMatrix r m B := by
  rw [physicalRowMatrix_eq_sum]
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply,sum_apply,axialL2Projection_finiteAxialTrace,hJ,ite_true]

theorem actualCrossing_trace_localized :
    (finiteAxialTrace crossingReferenceRows).comp
      (actualCrossing.comp (finiteAxialTrace crossingReferenceRows)) = actualCrossing := by
  rw [actualCrossing_eq_physicalRowMatrix,physicalRowMatrix_trace_right _ _ _ sixRowLabel_mem,
    physicalRowMatrix_trace_left _ _ _ sixRowLabel_mem]

theorem actualReferenceRowOperator_ten_trace :
    actualReferenceRowOperator.comp (finiteAxialTrace tenReferenceRows) = actualReferenceRowOperator :=
  physicalRowMatrix_trace_right _ _ _ tenRowLabel_mem _

theorem actualReferenceAdjointRowOperator_ten_trace :
    actualReferenceAdjointRowOperator.comp (finiteAxialTrace tenReferenceRows) =
      actualReferenceAdjointRowOperator :=
  physicalRowMatrix_trace_right _ _ _ tenRowLabel_mem _

theorem referenceRowEntryCap_comm (r m : ℤ) : referenceRowEntryCap r m = referenceRowEntryCap m r := by
  by_cases h : r=m
  · simp [h]
  · have hOuter : sameOuterSign r m = sameOuterSign m r := by
      unfold sameOuterSign
      congr 1
      aesop
    have hLag : (r-m).natAbs = (m-r).natAbs := by
      rw [← neg_sub,Int.natAbs_neg]
    simp only [referenceRowEntryCap,h,Ne.symm h,hOuter,hLag,ite_false]
    split_ifs <;> ring

theorem actualReferenceAdjointRowOperator_norm_lt_thirty :
    ‖actualReferenceAdjointRowOperator‖ < 30 := by
  unfold actualReferenceAdjointRowOperator
  refine (physicalRowMatrix_norm_le _ _ sixRowLabel_injective tenRowLabel_injective _).trans_lt ?_
  apply referenceRows_norm_lt_thirty
  intro i j
  rw [ContinuousLinearMap.adjoint.norm_map,referenceRowEntryCap_comm]
  exact literalRetainedEntry_norm_le_of_rounded _ _ (norm_shiftedAxialMomentum_le_roundedMomentum j)
    (norm_shiftedAxialMomentum_six_le i)

set_option maxHeartbeats 800000 in
private theorem retainedPencil_actualCrossing_adjoint_eq (e : ℝ) (β : TransversePhase) :
    (retainedPencil e β actualCrossing).adjoint =
      (normalizedPencil e β).adjoint-(formGraphValue 0).adjoint.comp
        (actualCrossing.adjoint.comp (formGraphValue 0)) := by
  let V := formGraphValue 0
  let K := V.adjoint.comp (actualCrossing.comp V)
  change (normalizedPencil e β-K).adjoint = _
  have hSub : (normalizedPencil e β-K).adjoint = (normalizedPencil e β).adjoint-K.adjoint := by
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, sub_apply, inner_sub_left, sub_apply, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  have hK : K.adjoint = V.adjoint.comp (actualCrossing.adjoint.comp V) := by
    simp only [K,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  exact hSub.trans (congrArg (fun L : formGraph 0 →L[ℂ] formGraph 0 => (normalizedPencil e β).adjoint-L) hK)

private theorem normalizedRow_rhs_eq {A K B : CellL2 →L[ℂ] CellL2}
    (h : B = (finiteAxialTrace crossingReferenceRows).comp A-K) (f v : CellL2)
    (n : Index) (hn : n 0 ∈ crossingReferenceRows) :
    mFourierCoeff (f+K v-A v) n = mFourierCoeff (f-B v) n := by
  rw [h,sub_apply,ContinuousLinearMap.comp_apply]
  simp only [← coefficientCLM_apply n,map_sub,map_add]
  simp only [coefficientCLM_apply,finiteAxialTrace_coeff,hn,ite_true]
  abel

/-- The actual retained weak equation gives the literal free transverse
denominator and the norm-controlled six-by-ten forcing. -/
theorem actualRetained_row_equation (e : ℝ) (β : TransversePhase) (u : formGraph 0)
    (f : CellL2) (hWeak : retainedPencil e β actualCrossing u = (formGraphValue 0).adjoint f)
    (n : Index) (hn : n 0 ∈ crossingReferenceRows) :
    ((freeTransverseEnergy 1 1 β (fun i => n i.succ)-e:ℝ):ℂ)*
        mFourierCoeff (formGraphValue 0 u) n =
      mFourierCoeff (f-actualReferenceRowOperator (formGraphValue 0 u)) n := by
  let V := formGraphValue 0
  have hT : sourceStationaryNormalizedPencil sourceAxialHeight e β u =
      V.adjoint (f+actualCrossing (V u)) := by
    rw [sourceStationaryNormalizedPencil_plus,map_add]
    change normalizedPencil e β u-V.adjoint (actualCrossing (V u)) = V.adjoint f at hWeak
    exact eq_add_of_sub_eq hWeak
  have hRow := sourceStationaryNormalizedRow_equation sourceAxialHeight e β u
    (f+actualCrossing (V u)) hT n hn
  change _ = mFourierCoeff (f+actualCrossing (V u)-bandRowValueOperator sourceAxialHeight (V u)) n at hRow
  rw [normalizedRow_rhs_eq actualReferenceRowOperator_eq_trace_band_sub_crossing f (V u) n hn]
    at hRow
  exact hRow

set_option maxHeartbeats 800000 in
theorem actualRetained_adjoint_row_equation (e : ℝ) (β : TransversePhase) (u : formGraph 0)
    (f : CellL2) (hWeak : (retainedPencil e β actualCrossing).adjoint u = (formGraphValue 0).adjoint f)
    (n : Index) (hn : n 0 ∈ crossingReferenceRows) :
    ((freeTransverseEnergy 1 1 β (fun i => n i.succ)-e:ℝ):ℂ)*
        mFourierCoeff (formGraphValue 0 u) n =
      mFourierCoeff (f-actualReferenceAdjointRowOperator (formGraphValue 0 u)) n := by
  let V := formGraphValue 0
  have hT : sourceStationaryNormalizedPencil (conj sourceAxialHeight) e β u =
      V.adjoint (f+actualCrossing.adjoint (V u)) := by
    rw [← sourceStationaryNormalizedPencil_adjoint,sourceStationaryNormalizedPencil_plus,map_add]
    rw [retainedPencil_actualCrossing_adjoint_eq] at hWeak
    change (normalizedPencil e β).adjoint u-V.adjoint (actualCrossing.adjoint (V u)) =
      V.adjoint f at hWeak
    exact eq_add_of_sub_eq hWeak
  have hRow := sourceStationaryNormalizedRow_equation (conj sourceAxialHeight) e β u
    (f+actualCrossing.adjoint (V u)) hT n hn
  change _ = mFourierCoeff (f+actualCrossing.adjoint (V u)-
    bandRowValueOperator (conj sourceAxialHeight) (V u)) n at hRow
  rw [normalizedRow_rhs_eq actualReferenceAdjointRowOperator_eq_trace_band_sub_crossing f (V u) n hn]
    at hRow
  exact hRow

end PeriodicAcoustic.Class56
