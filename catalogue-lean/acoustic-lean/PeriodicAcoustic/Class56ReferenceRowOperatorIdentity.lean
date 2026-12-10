import PeriodicAcoustic.Class56RetainedRowNorm
import PeriodicAcoustic.Class56NormalizedRowEquation
import PeriodicAcoustic.Class39OpticalFamilyCriterion

/-! The literal bounded reference row matrices are exactly the
normalized axial band forcing less the actual omitted crossing. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class39 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

theorem tenRowLabel_image : Finset.univ.image tenRowLabel = tenReferenceRows := by
  ext r
  simp only [Finset.mem_image,Finset.mem_univ,true_and,tenReferenceRows,Finset.mem_Icc]
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    unfold tenRowLabel
    omega
  · rintro ⟨hl,hh⟩
    refine ⟨⟨(r+5).toNat,by omega⟩,?_⟩
    unfold tenRowLabel
    dsimp
    omega

private theorem crossingReferenceRows_subset_ten : crossingReferenceRows ⊆ tenReferenceRows := by
  intro r hr
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hr
  apply Finset.mem_Icc.mpr
  exact ⟨by omega,by omega⟩

theorem sum_six_ten {X : Type*} [AddCommMonoid X] (F : ℤ → ℤ → X) :
    (∑ i : Fin 6, ∑ j : Fin 10, F (sixRowLabel i) (tenRowLabel j)) =
      ∑ r ∈ crossingReferenceRows, ∑ m ∈ tenReferenceRows, F r m := by
  rw [← sixRowLabel_image,← tenRowLabel_image]
  simp_rw [Finset.sum_image (fun _ _ _ _ h => sixRowLabel_injective h),
    Finset.sum_image (fun _ _ _ _ h => tenRowLabel_injective h)]

private def sourceLiteralHop (r m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  normalizedPhysicalAxialHop alpha rawSign_alpha_continuous r m

private theorem sourceLiteralHop_eq_scaled (r m : ℤ) :
    sourceLiteralHop r m = ((physicalScale:ℂ)⁻¹) •
      finiteAxialHop alpha rawSign_alpha_continuous sourceAxialHeight r m :=
  normalizedPhysicalAxialHop_eq_scaled _ _ _ _

private theorem sourceLiteralHop_adjoint_eq_scaled (r m : ℤ) :
    (sourceLiteralHop m r).adjoint = ((physicalScale:ℂ)⁻¹) •
      finiteAxialHop alpha rawSign_alpha_continuous (conj sourceAxialHeight) r m := by
  have hP (a : ℤ) : (axialL2Projection a).adjoint = axialL2Projection a := by
    simpa [finiteAxialTrace] using finiteAxialTrace_adjoint ({a}:Finset ℤ)
  have hA : (axialProfileMultiplier alpha rawSign_alpha_continuous).adjoint =
      axialProfileMultiplier alpha rawSign_alpha_continuous :=
    axialProfileMultiplier_isSelfAdjoint alpha rawSign_alpha_continuous
  simp only [sourceLiteralHop_eq_scaled,map_smulₛₗ,map_inv₀,Complex.conj_ofReal,finiteAxialHop,
    ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc,hP,hA]
  congr 2
  unfold axialHopMomentum
  simp only [map_add,map_mul,Complex.conj_ofReal]
  ring

theorem literalRetainedEntry_add_omitted (r m : ℤ) :
    literalRetainedEntry r m+literalOmittedEntry r m = sourceLiteralHop r m := by
  by_cases h : sourceReferenceGroup r = sourceReferenceGroup m
  · simp [literalRetainedEntry,literalOmittedEntry,h,sourceLiteralHop]
  · rw [literalRetainedEntry,ite_eq_right h,literalOmittedEntry,ite_eq_right h]
    have hTerm : sourceLiteralHop r m-
        normalizedPhysicalAxialHop crossingProfile crossingProfile_continuous r m =
          if (r-m).natAbs = 1 then restoredMeanHop r m else 0 := by
      have hNorm : sourceLiteralHop r m = normalizedReferenceHop r m := sourceLiteralHop_eq_scaled r m
      rw [hNorm,normalizedPhysicalAxialHop_eq_scaled]
      have hAbs : (|r-m| = 1) ↔ (r-m).natAbs = 1 := by
        rw [← Int.natCast_natAbs]
        norm_cast
      have hEq := normalizedReferenceHop_sub_corrected r m
      change normalizedReferenceHop r m-((physicalScale:ℂ)⁻¹) •
        finiteAxialHop crossingProfile crossingProfile_continuous sourceAxialHeight r m = _ at hEq
      simp only [hAbs] at hEq
      exact hEq
    rw [← hTerm,sub_add_cancel]

private theorem literalOmittedEntry_zero_largeLag (r m : ℤ) (h : 2 < |r-m|) :
    literalOmittedEntry r m = 0 := by
  by_cases hG : sourceReferenceGroup r = sourceReferenceGroup m
  · simp [literalOmittedEntry,hG]
  · rw [literalOmittedEntry,ite_eq_right hG]
    apply norm_le_zero_iff.mp
    have hh := normalizedCorrectedHop_norm r m
    have h0 : r-m ≠ 0 := by intro hz; simp [hz] at h
    rw [← Int.natCast_natAbs] at h
    have h1 : (r-m).natAbs ≠ 1 := by omega
    have h2 : (r-m).natAbs ≠ 2 := by omega
    simpa [axialSliceCap,h0,h1,h2] using hh

private theorem literalOmittedEntry_zero_of_col_outside (r m : ℤ) (hm : m ∉ crossingReferenceRows) :
    literalOmittedEntry r m = 0 := by
  by_cases hg : sourceReferenceGroup r = sourceReferenceGroup m
  · simp [literalOmittedEntry,hg]
  · apply literalOmittedEntry_zero_largeLag
    by_contra! h
    exact hm (crossing_labels_in_rows r m hg h).2

private theorem literalOmittedEntry_zero_of_row_outside (r m : ℤ) (hr : r ∉ crossingReferenceRows) :
    literalOmittedEntry r m = 0 := by
  by_cases hg : sourceReferenceGroup r = sourceReferenceGroup m
  · simp [literalOmittedEntry,hg]
  · apply literalOmittedEntry_zero_largeLag
    by_contra! h
    exact hr (crossing_labels_in_rows r m hg h).1

theorem actualCrossing_eq_sum_six_ten :
    actualCrossing = ∑ r ∈ crossingReferenceRows, ∑ m ∈ tenReferenceRows, literalOmittedEntry r m := by
  rw [actualCrossing_eq_sum_literalOmittedEntry]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_subset crossingReferenceRows_subset_ten ?_
  intro m _ hm
  exact literalOmittedEntry_zero_of_col_outside r m hm

theorem actualCrossing_adjoint_eq_sum_six_ten :
    actualCrossing.adjoint = ∑ r ∈ crossingReferenceRows, ∑ m ∈ tenReferenceRows,
      (literalOmittedEntry m r).adjoint := by
  rw [actualCrossing_eq_sum_literalOmittedEntry]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_subset crossingReferenceRows_subset_ten ?_
  intro m _ hm
  rw [literalOmittedEntry_zero_of_row_outside m r hm,map_zero]

def bandRowValueOperator (s : ℂ) : CellL2 →L[ℂ] CellL2 :=
  ((physicalScale:ℂ)⁻¹) • finiteDegreeAxialRowCoupling 3 2 s alpha rawSign_alpha_continuous

private theorem trace_bandRowValueOperator_eq_sum (s : ℂ) :
    (finiteAxialTrace crossingReferenceRows).comp (bandRowValueOperator s) =
      ∑ r ∈ crossingReferenceRows, ∑ m ∈ tenReferenceRows,
        ((physicalScale:ℂ)⁻¹) • finiteAxialHop alpha rawSign_alpha_continuous s r m := by
  ext f : 1
  simp only [finiteAxialTrace,ContinuousLinearMap.comp_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro r hr
  have h := congrArg (fun L : CellL2 →L[ℂ] CellL2 => L f) (normalizedLiteralBandRow_eq_sum s r hr)
  simpa only [bandRowValueOperator,ContinuousLinearMap.comp_apply,sum_apply,smul_apply] using h

theorem actualReferenceRowOperator_eq_trace_band_sub_crossing :
    actualReferenceRowOperator =
      (finiteAxialTrace crossingReferenceRows).comp (bandRowValueOperator sourceAxialHeight)-actualCrossing := by
  rw [actualReferenceRowOperator_eq_sum,sum_six_ten,trace_bandRowValueOperator_eq_sum,
    actualCrossing_eq_sum_six_ten,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← sourceLiteralHop_eq_scaled,← literalRetainedEntry_add_omitted,add_sub_cancel_right]

def actualReferenceAdjointRowOperator : CellL2 →L[ℂ] CellL2 :=
  physicalRowMatrix sixRowLabel tenRowLabel
    (fun i j => (literalRetainedEntry (tenRowLabel j) (sixRowLabel i)).adjoint)

theorem actualReferenceAdjointRowOperator_eq_sum :
    actualReferenceAdjointRowOperator = ∑ i : Fin 6, ∑ j : Fin 10,
      (literalRetainedEntry (tenRowLabel j) (sixRowLabel i)).adjoint := by
  rw [actualReferenceAdjointRowOperator,physicalRowMatrix_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hP (a : ℤ) : (axialL2Projection a).adjoint = axialL2Projection a := by
    simpa [finiteAxialTrace] using finiteAxialTrace_adjoint ({a}:Finset ℤ)
  have h := congrArg ContinuousLinearMap.adjoint
    (literalRetainedEntry_localized (tenRowLabel j) (sixRowLabel i))
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,hP,hP,
    ContinuousLinearMap.comp_assoc] at h
  exact h

theorem actualReferenceAdjointRowOperator_eq_trace_band_sub_crossing :
    actualReferenceAdjointRowOperator =
      (finiteAxialTrace crossingReferenceRows).comp (bandRowValueOperator (conj sourceAxialHeight))-
      actualCrossing.adjoint := by
  rw [actualReferenceAdjointRowOperator_eq_sum,
    sum_six_ten (fun r m => (literalRetainedEntry m r).adjoint),trace_bandRowValueOperator_eq_sum,
    actualCrossing_adjoint_eq_sum_six_ten,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← sourceLiteralHop_adjoint_eq_scaled,← literalRetainedEntry_add_omitted,map_add,
    add_sub_cancel_right]

end PeriodicAcoustic.Class56
