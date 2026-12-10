import PeriodicAcoustic.Class56PhysicalHopBounds
import PeriodicAcoustic.Class56PhysicalRowMatrix

/-! The exact omitted physical operator has the literal six-by-six
matrix and satisfies the source norm bound. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class38

attribute [local instance] circleHaarMeasureSpace

theorem sixRowLabel_injective : Function.Injective sixRowLabel := by
  intro i j hij
  apply Fin.ext
  unfold sixRowLabel at hij
  omega

theorem tenRowLabel_injective : Function.Injective tenRowLabel := by
  intro i j hij
  apply Fin.ext
  unfold tenRowLabel at hij
  omega

theorem sixRowLabel_image : Finset.univ.image sixRowLabel = crossingReferenceRows := by
  ext r
  simp only [Finset.mem_image,Finset.mem_univ,true_and,crossingReferenceRows,Finset.mem_Icc]
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    unfold sixRowLabel
    omega
  · rintro ⟨hl,hh⟩
    refine ⟨⟨(r+3).toNat,by omega⟩,?_⟩
    unfold sixRowLabel
    dsimp
    omega

theorem sameOuterSign_group (r m : ℤ) (h : sameOuterSign r m = true) :
    sourceReferenceGroup r = sourceReferenceGroup m := by
  have hs : (1 ≤ r ∧ 1 ≤ m) ∨ (r ≤ -2 ∧ m ≤ -2) := of_decide_eq_true h
  rcases hs with ⟨hr,hm⟩ | ⟨hr,hm⟩
  · simp [sourceReferenceGroup,show ¬ r ≤ -2 by omega,show ¬ m ≤ -2 by omega,
      show r ≠ -1 by omega,show m ≠ -1 by omega,show r ≠ 0 by omega,show m ≠ 0 by omega]
  · simp [sourceReferenceGroup,hr,hm]

theorem norm_shiftedAxialMomentum_six_le (i : Fin 6) :
    ‖shiftedAxialMomentum (sixRowLabel i)‖ ≤ (roundedMomentum (sixRowLabel i):ℝ) := by
  let j : Fin 10 := ⟨i.val+2,by omega⟩
  have hj : tenRowLabel j = sixRowLabel i := by
    unfold tenRowLabel sixRowLabel
    dsimp [j]
    omega
  rw [← hj]
  exact norm_shiftedAxialMomentum_le_roundedMomentum j

def literalOmittedEntry (r m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  if sourceReferenceGroup r = sourceReferenceGroup m then 0
  else normalizedPhysicalAxialHop crossingProfile crossingProfile_continuous r m

theorem actualCrossing_eq_sum_literalOmittedEntry :
    actualCrossing = ∑ r ∈ crossingReferenceRows, ∑ m ∈ crossingReferenceRows, literalOmittedEntry r m := by
  rw [actualCrossing_eq_normalized_corrected_bridge,finiteAxialBridge,sourceCrossingPairs,Finset.sum_filter]
  change ((physicalScale:ℂ)⁻¹) •
    (∑ a ∈ crossingReferenceRows ×ˢ crossingReferenceRows,
      if sourceReferenceGroup a.2 ≠ sourceReferenceGroup a.1 then
        finiteAxialHop crossingProfile crossingProfile_continuous ((Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I)
          a.2 a.1 else 0) = _
  rw [Finset.sum_product]
  simp_rw [Finset.smul_sum,smul_ite,smul_zero]
  have hScaled (r m : ℤ) : ((physicalScale:ℂ)⁻¹) • finiteAxialHop crossingProfile
      crossingProfile_continuous ((Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I) r m =
      normalizedPhysicalAxialHop crossingProfile crossingProfile_continuous r m :=
    (normalizedPhysicalAxialHop_eq_scaled _ _ _ _).symm
  simp_rw [hScaled]
  unfold literalOmittedEntry
  simp_rw [ite_not]
  exact Finset.sum_comm

private theorem literalOmittedEntry_localized (r m : ℤ) :
    (axialL2Projection r).comp ((literalOmittedEntry r m).comp (axialL2Projection m)) =
      literalOmittedEntry r m := by
  by_cases h : sourceReferenceGroup r = sourceReferenceGroup m
  · simp [literalOmittedEntry,h]
  · rw [literalOmittedEntry,ite_eq_right h,normalizedPhysicalAxialHop_localized]

theorem literalOmittedEntry_norm_le (i j : Fin 6) :
    ‖literalOmittedEntry (sixRowLabel i) (sixRowLabel j)‖ ≤
      (omittedRowEntryCap (sixRowLabel i) (sixRowLabel j):ℝ) := by
  let r := sixRowLabel i
  let m := sixRowLabel j
  change ‖literalOmittedEntry r m‖ ≤ (omittedRowEntryCap r m:ℝ)
  have hR : 0 ≤ (roundedMomentum r:ℝ) := by exact_mod_cast roundedMomentum_nonneg r
  have hM0 : 0 ≤ (roundedMomentum m:ℝ) := by exact_mod_cast roundedMomentum_nonneg m
  by_cases h : sourceReferenceGroup r = sourceReferenceGroup m
  · rw [literalOmittedEntry,ite_eq_left h,norm_zero]
    unfold omittedRowEntryCap
    split_ifs <;> push_cast <;> positivity
  · have hOuter : sameOuterSign r m = false := by
      cases hh : sameOuterSign r m
      · rfl
      · exact (h (sameOuterSign_group r m hh)).elim
    have hLag : r-m ≠ 0 := sub_ne_zero.mpr (fun he => h (congrArg sourceReferenceGroup he))
    rw [literalOmittedEntry,ite_eq_right h]
    refine (normalizedCorrectedHop_norm r m).trans ?_
    have hM := mul_le_mul (norm_shiftedAxialMomentum_six_le i) (norm_shiftedAxialMomentum_six_le j)
      (norm_nonneg _) hR
    calc
      _ ≤ (roundedMomentum r:ℝ)*(roundedMomentum m:ℝ)*axialSliceCap (23/40) (r-m) :=
        mul_le_mul_of_nonneg_right hM (axialSliceCap_nonneg (by norm_num) _)
      _ = _ := by
        simp only [omittedRowEntryCap,hOuter,Bool.false_eq_true,ite_false,axialSliceCap,hLag,
          Rat.cast_mul]
        split_ifs <;> norm_num <;> ring

theorem actualCrossing_eq_physicalRowMatrix :
    actualCrossing =
      physicalRowMatrix sixRowLabel sixRowLabel
        (fun i j => literalOmittedEntry (sixRowLabel i) (sixRowLabel j)) := by
  rw [actualCrossing_eq_sum_literalOmittedEntry,physicalRowMatrix_eq_sum,← sixRowLabel_image]
  simp_rw [literalOmittedEntry_localized,Finset.sum_image (fun _ _ _ _ h => sixRowLabel_injective h)]

/-- The literal bounded crossing satisfies the source's sharp six-row
Schur estimate on the actual physical value space. -/
theorem actualCrossing_norm_lt_twelveFifths :
    ‖actualCrossing‖ < 12/5 := by
  rw [actualCrossing_eq_physicalRowMatrix]
  exact (physicalRowMatrix_norm_le _ _ sixRowLabel_injective sixRowLabel_injective _).trans_lt
    (omittedRows_norm_lt_twelveFifths _ literalOmittedEntry_norm_le)

end PeriodicAcoustic.Class56
