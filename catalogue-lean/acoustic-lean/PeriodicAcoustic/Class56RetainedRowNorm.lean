import PeriodicAcoustic.Class56OmittedRowNorm

/-! The rectangular retained physical row operator has the actual
source coefficients and norm strictly less than thirty. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class38 Class49

attribute [local instance] circleHaarMeasureSpace

theorem group_sameOuterSign_of_ne {r m : ℤ} (h : sourceReferenceGroup r = sourceReferenceGroup m)
    (hne : r ≠ m) : sameOuterSign r m = true := by
  unfold sameOuterSign
  apply decide_eq_true
  unfold sourceReferenceGroup at h
  split_ifs at h <;> simp_all
  omega

theorem restoredMeanHop_localized (r m : ℤ) :
    (axialL2Projection r).comp ((restoredMeanHop r m).comp (axialL2Projection m)) =
      restoredMeanHop r m := by
  ext f : 1
  simp only [restoredMeanHop,ContinuousLinearMap.comp_apply,smul_apply,map_smul,
    axialL2Projection_idempotent]
  rw [axialL2Projection_character_shift]
  have hm : r-(g (r-m) 0 0) 0 = m := by
    change r-(r-m) = m
    omega
  rw [hm,axialL2Projection_idempotent]

theorem restoredMeanHop_norm_le (r m : ℤ) :
    ‖restoredMeanHop r m‖ ≤ (3/40:ℝ)*‖shiftedAxialMomentum r‖*‖shiftedAxialMomentum m‖ := by
  have hχ : ‖(characterL2Mul (g (r-m) 0 0)).comp (axialL2Projection m)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul,ContinuousLinearMap.comp_apply,characterL2Mul_norm_eq]
    exact axialL2Projection_norm_le _ _
  have hC : ‖(-3/40:ℂ)‖ = (3/40:ℝ) := by norm_num [norm_div]
  rw [restoredMeanHop,norm_smul,norm_mul,norm_mul,hC]
  exact (mul_le_mul_of_nonneg_left hχ (by positivity)).trans_eq (mul_one _)

def literalRetainedEntry (r m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  if sourceReferenceGroup r = sourceReferenceGroup m then
    normalizedPhysicalAxialHop alpha rawSign_alpha_continuous r m
  else if (r-m).natAbs = 1 then restoredMeanHop r m
  else 0

theorem literalRetainedEntry_localized (r m : ℤ) :
    (axialL2Projection r).comp ((literalRetainedEntry r m).comp (axialL2Projection m)) =
      literalRetainedEntry r m := by
  unfold literalRetainedEntry
  split_ifs with hGroup hStep
  · exact normalizedPhysicalAxialHop_localized _ _ _ _
  · exact restoredMeanHop_localized r m
  · simp

theorem literalRetainedEntry_norm_le_of_rounded (r m : ℤ)
    (hr : ‖shiftedAxialMomentum r‖ ≤ (roundedMomentum r:ℝ))
    (hm : ‖shiftedAxialMomentum m‖ ≤ (roundedMomentum m:ℝ)) :
    ‖literalRetainedEntry r m‖ ≤ (referenceRowEntryCap r m:ℝ) := by
  have hR : 0 ≤ (roundedMomentum r:ℝ) := by exact_mod_cast roundedMomentum_nonneg r
  have hRoll : ‖shiftedAxialMomentum r‖*‖shiftedAxialMomentum m‖ ≤
      (roundedMomentum r:ℝ)*(roundedMomentum m:ℝ) :=
    mul_le_mul hr hm (norm_nonneg _) hR
  by_cases he : r = m
  · rw [literalRetainedEntry,ite_eq_left (congrArg sourceReferenceGroup he),referenceRowEntryCap,ite_eq_left he]
    rw [← he]
    refine (normalizedLiteralHop_norm r r).trans_eq ?_
    rw [sub_self,axialSliceCap,ite_eq_left rfl,← pow_two,norm_shiftedAxialMomentum_sq]
    push_cast
    ring
  · by_cases hGroup : sourceReferenceGroup r = sourceReferenceGroup m
    · have hOuter := group_sameOuterSign_of_ne hGroup he
      have hLag : r-m ≠ 0 := sub_ne_zero.mpr he
      rw [literalRetainedEntry,ite_eq_left hGroup]
      refine (normalizedLiteralHop_norm r m).trans ?_
      calc
        _ ≤ (roundedMomentum r:ℝ)*(roundedMomentum m:ℝ)*axialSliceCap (1/2) (r-m) :=
          mul_le_mul_of_nonneg_right hRoll (axialSliceCap_nonneg (by norm_num) _)
        _ = _ := by
          simp only [referenceRowEntryCap,he,hOuter,ite_true,ite_false,
            axialSliceCap,hLag,Rat.cast_mul]
          split_ifs <;> norm_num <;> ring
    · have hOuter : sameOuterSign r m = false := by
        cases hh : sameOuterSign r m
        · rfl
        · exact (hGroup (sameOuterSign_group r m hh)).elim
      by_cases hStep : (r-m).natAbs = 1
      · rw [literalRetainedEntry,ite_eq_right hGroup,ite_eq_left hStep]
        refine (restoredMeanHop_norm_le r m).trans ?_
        calc
          _ = (3/40:ℝ)*(‖shiftedAxialMomentum r‖*‖shiftedAxialMomentum m‖) := by ring
          _ ≤ (3/40:ℝ)*((roundedMomentum r:ℝ)*(roundedMomentum m:ℝ)) :=
            mul_le_mul_of_nonneg_left hRoll (by norm_num)
          _ = _ := by
            simp only [referenceRowEntryCap,he,hOuter,hStep,Bool.false_eq_true,ite_false,
              ite_true,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
            ring
      · simp [literalRetainedEntry,referenceRowEntryCap,he,hOuter,hGroup,hStep]

theorem literalRetainedEntry_norm_le (i : Fin 6) (j : Fin 10) :
    ‖literalRetainedEntry (sixRowLabel i) (tenRowLabel j)‖ ≤
      (referenceRowEntryCap (sixRowLabel i) (tenRowLabel j):ℝ) :=
  literalRetainedEntry_norm_le_of_rounded _ _ (norm_shiftedAxialMomentum_six_le i)
    (norm_shiftedAxialMomentum_le_roundedMomentum j)

def actualReferenceRowOperator : CellL2 →L[ℂ] CellL2 :=
  physicalRowMatrix sixRowLabel tenRowLabel
    (fun i j => literalRetainedEntry (sixRowLabel i) (tenRowLabel j))

theorem actualReferenceRowOperator_eq_sum :
    actualReferenceRowOperator = ∑ i : Fin 6, ∑ j : Fin 10,
      literalRetainedEntry (sixRowLabel i) (tenRowLabel j) := by
  rw [actualReferenceRowOperator,physicalRowMatrix_eq_sum]
  simp only [literalRetainedEntry_localized]

theorem actualReferenceRowOperator_norm_lt_thirty : ‖actualReferenceRowOperator‖ < 30 := by
  unfold actualReferenceRowOperator
  exact (physicalRowMatrix_norm_le _ _ sixRowLabel_injective tenRowLabel_injective _).trans_lt
    (referenceRows_norm_lt_thirty _ literalRetainedEntry_norm_le)

end PeriodicAcoustic.Class56
