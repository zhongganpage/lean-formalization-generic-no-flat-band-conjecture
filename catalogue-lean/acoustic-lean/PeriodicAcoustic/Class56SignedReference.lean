import PeriodicAcoustic.Class56ReferenceSign
import PeriodicAcoustic.Class56RestoredMeanBounds
import PeriodicAcoustic.Class56PositiveOuterReserve
import PeriodicAcoustic.Class56CenterDiagonal
import PeriodicAcoustic.Class56NormalizedNegativeReserve

/-! The retained physical reference keeps enough signed mass on its
six and ten boundary rows and is injective on the weak graph. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

def referenceRowMass (r : ℤ) (u : formGraph 0) :=
  ‖axialL2Projection r (formGraphValue 0 u)‖^2

private theorem rowMass_nonneg (r : ℤ) (u : formGraph 0) : 0 ≤ referenceRowMass r u := sq_nonneg _

private theorem rowMass_block (r : ℤ) (u : formGraph 0) :
    referenceRowMass r (sourceReferenceProjection (sourceReferenceGroup r) u) = referenceRowMass r u := by
  have h := congrArg (fun v => ‖formGraphValue 0 v‖^2)
    (sourceReferenceProjection_axialRow (sourceReferenceGroup r) r u)
  rw [ite_eq_left rfl] at h
  simpa only [axialProjection_value,referenceRowMass] using h

private theorem centerRowMass_neg (u : formGraph 0) :
    ‖formGraphValue 0 (sourceReferenceProjection 1 u)‖^2 = referenceRowMass (-1) u := by
  rw [sourceReferenceProjection_center_neg,axialProjection_value,referenceRowMass]

private theorem centerRowMass_zero (u : formGraph 0) :
    ‖formGraphValue 0 (sourceReferenceProjection 2 u)‖^2 = referenceRowMass 0 u := by
  rw [sourceReferenceProjection_center_zero,axialProjection_value,referenceRowMass]

private theorem positiveReserve_firstFour_after_debit (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    (3/40:ℝ)*referenceRowMass 1 u+(1/20:ℝ)*
      (referenceRowMass 1 u+referenceRowMass 2 u+referenceRowMass 3 u+referenceRowMass 4 u) ≤
      (inner ℂ u (normalizedPencil e β u)).im := by
  let f := formGraphValue 0 u
  have h := normalizedPencil_positiveOuter_firstFour e β u hu
  have h3 := axialProjection_sq_le_twice_dominantFactor 3 f
  have h4 := axialProjection_sq_le_twice_dominantFactor 4 f
  change referenceRowMass 3 u ≤ _ at h3
  change referenceRowMass 4 u ≤ _ at h4
  norm_num at h3 h4
  have h3' : referenceRowMass 3 u ≤ 2*‖axialL2Projection 3
      (characterFactorValue (Class49.g 2 0 1) 1 f)‖^2+2*referenceRowMass 1 u := h3
  have h4' : referenceRowMass 4 u ≤ 2*‖axialL2Projection 4
      (characterFactorValue (Class49.g 2 0 1) 1 f)‖^2+2*referenceRowMass 2 u := h4
  change (11/40:ℝ)*referenceRowMass 1 u+(157/200:ℝ)*referenceRowMass 2 u+
    (1/10:ℝ)*‖axialL2Projection 3 (characterFactorValue (Class49.g 2 0 1) 1 f)‖^2+
    (1/10:ℝ)*‖axialL2Projection 4 (characterFactorValue (Class49.g 2 0 1) 1 f)‖^2 ≤ _ at h
  linarith only [h,h3',h4',rowMass_nonneg 1 u,rowMass_nonneg 2 u]

private theorem positiveReserve_firstTwo (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    (11/40:ℝ)*referenceRowMass 1 u+(157/200:ℝ)*referenceRowMass 2 u ≤
      (inner ℂ u (normalizedPencil e β u)).im := by
  have h := normalizedPencil_positiveOuter_firstFour e β u hu
  dsimp only at h
  unfold referenceRowMass
  linarith only [h,sq_nonneg ‖axialL2Projection 3
    (characterFactorValue (Class49.g 2 0 1) 1 (formGraphValue 0 u))‖,
    sq_nonneg ‖axialL2Projection 4 (characterFactorValue (Class49.g 2 0 1) 1 (formGraphValue 0 u))‖]

private theorem signedReferenceIm_eq (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    let x (j : Fin 4) := sourceReferenceProjection j u
    (inner ℂ (sourceReferenceSign u) (retainedPencil e β actualCrossing u)).im =
      -(inner ℂ (x 0) (normalizedPencil e β (x 0))).im-
      (inner ℂ (x 1) (normalizedPencil e β (x 1))).im+
      (inner ℂ (x 2) (normalizedPencil e β (x 2))).im+
      (inner ℂ (x 3) (normalizedPencil e β (x 3))).im+
      (inner ℂ (formGraphValue 0 (sourceReferenceSign u)) (restoredMeanLinks (formGraphValue 0 u))).im := by
  dsimp only
  rw [retainedPencil_eq_blocks_add_restoredLinks,add_apply,inner_add_right,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply,sourceReferenceCompression_signed_inner]
  simp only [Complex.add_im,Complex.sub_im,Complex.neg_im]

private theorem signedCenter_neg (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (1/2:ℝ)*referenceRowMass (-1) u ≤
      -(inner ℂ (sourceReferenceProjection 1 u) (normalizedPencil e β (sourceReferenceProjection 1 u))).im := by
  have hfix : axialProjection (-1) (sourceReferenceProjection 1 u) = sourceReferenceProjection 1 u := by
    rw [sourceReferenceProjection_center_neg,axialProjection_idempotent]
  have h := normalizedPencil_centerRow_signed e β (-1) (Or.inl rfl) _ hfix
  rw [centerRowMass_neg] at h
  norm_num [halfShiftSign] at h
  exact h

private theorem signedCenter_zero (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (1/2:ℝ)*referenceRowMass 0 u ≤
      (inner ℂ (sourceReferenceProjection 2 u) (normalizedPencil e β (sourceReferenceProjection 2 u))).im := by
  have hfix : axialProjection 0 (sourceReferenceProjection 2 u) = sourceReferenceProjection 2 u := by
    rw [sourceReferenceProjection_center_zero,axialProjection_idempotent]
  have h := normalizedPencil_centerRow_signed e β 0 (Or.inr rfl) _ hfix
  rw [centerRowMass_zero] at h
  norm_num [halfShiftSign] at h
  exact h

private theorem signedRestoredCosts (u : formGraph 0) :
    -(3/40:ℝ)*(referenceRowMass (-2) u+referenceRowMass (-1) u)-
      (3/80:ℝ)*(referenceRowMass (-1) u+referenceRowMass 0 u)-
      (3/40:ℝ)*(referenceRowMass 0 u+referenceRowMass 1 u) ≤
      (inner ℂ (formGraphValue 0 (sourceReferenceSign u))
        (restoredMeanLinks (formGraphValue 0 u))).im :=
  restoredMeanLinks_signed_im_lower _ _ (fun r => sourceReferenceSign_value_projection r u)

private theorem signedNeg_firstTwo (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (11/40:ℝ)*referenceRowMass (-2) u+(157/200:ℝ)*referenceRowMass (-3) u ≤
      -(inner ℂ (sourceReferenceProjection 0 u) (normalizedPencil e β (sourceReferenceProjection 0 u))).im := by
  have h := normalizedPencil_negativeOuter_firstTwo e β _ (sourceReferenceProjection_negative_support u)
  change (11/40:ℝ)*referenceRowMass (-2) (sourceReferenceProjection 0 u)+
    (157/200:ℝ)*referenceRowMass (-3) (sourceReferenceProjection 0 u) ≤ _ at h
  rwa [← rowMass_block (-2) u,← rowMass_block (-3) u]

private theorem signedPos_firstTwo (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (11/40:ℝ)*referenceRowMass 1 u+(157/200:ℝ)*referenceRowMass 2 u ≤
      (inner ℂ (sourceReferenceProjection 3 u) (normalizedPencil e β (sourceReferenceProjection 3 u))).im := by
  rw [← rowMass_block 1 u,← rowMass_block 2 u]
  exact positiveReserve_firstTwo e β _ (sourceReferenceProjection_positive_support u)

private theorem signedNeg_firstFour (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (3/40:ℝ)*referenceRowMass (-2) u+(1/20:ℝ)*
      (referenceRowMass (-2) u+referenceRowMass (-3) u+referenceRowMass (-4) u+referenceRowMass (-5) u)+
      (3/200:ℝ)*‖formGraphValue 0 (sourceReferenceProjection 0 u)‖^2 ≤
      -(inner ℂ (sourceReferenceProjection 0 u) (normalizedPencil e β (sourceReferenceProjection 0 u))).im := by
  rw [← rowMass_block (-2) u,← rowMass_block (-3) u,← rowMass_block (-4) u,← rowMass_block (-5) u]
  exact normalizedPencil_negativeOuter_firstFour_after_debit e β _ (sourceReferenceProjection_negative_support u)

private theorem signedPos_firstFour (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (3/40:ℝ)*referenceRowMass 1 u+(1/20:ℝ)*
      (referenceRowMass 1 u+referenceRowMass 2 u+referenceRowMass 3 u+referenceRowMass 4 u) ≤
      (inner ℂ (sourceReferenceProjection 3 u) (normalizedPencil e β (sourceReferenceProjection 3 u))).im := by
  rw [← rowMass_block 1 u,← rowMass_block 2 u,← rowMass_block 3 u,← rowMass_block 4 u]
  exact positiveReserve_firstFour_after_debit e β _ (sourceReferenceProjection_positive_support u)

/-- The exact retained physical comparison controls the six-row mass. -/
theorem retainedPencil_signed_sixRows (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (1/5:ℝ)*(referenceRowMass (-3) u+referenceRowMass (-2) u+referenceRowMass (-1) u+
      referenceRowMass 0 u+referenceRowMass 1 u+referenceRowMass 2 u) ≤
      (inner ℂ (sourceReferenceSign u) (retainedPencil e β actualCrossing u)).im := by
  rw [signedReferenceIm_eq]
  linarith only [signedNeg_firstTwo e β u,signedPos_firstTwo e β u,signedCenter_neg e β u,
    signedCenter_zero e β u,signedRestoredCosts u,rowMass_nonneg (-3) u,rowMass_nonneg (-1) u,
    rowMass_nonneg 0 u,rowMass_nonneg 2 u]

/-- The same reference separately controls the ten-row mass. -/
theorem retainedPencil_signed_tenRows (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (1/20:ℝ)*(referenceRowMass (-5) u+referenceRowMass (-4) u+referenceRowMass (-3) u+referenceRowMass (-2) u+
      referenceRowMass (-1) u+referenceRowMass 0 u+referenceRowMass 1 u+referenceRowMass 2 u+referenceRowMass 3 u+referenceRowMass 4 u) ≤
      (inner ℂ (sourceReferenceSign u) (retainedPencil e β actualCrossing u)).im := by
  rw [signedReferenceIm_eq]
  linarith only [signedNeg_firstFour e β u,signedPos_firstFour e β u,signedCenter_neg e β u,
    signedCenter_zero e β u,signedRestoredCosts u,rowMass_nonneg (-1) u,rowMass_nonneg 0 u,
    sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 0 u)‖]

private theorem referenceRowMass_sign (r : ℤ) (u : formGraph 0) :
    referenceRowMass r (sourceReferenceSign u) = referenceRowMass r u := by
  rw [referenceRowMass,referenceRowMass,sourceReferenceSign_projection_norm]

theorem retainedPencil_adjoint_signed_sixRows (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (1/5:ℝ)*(referenceRowMass (-3) u+referenceRowMass (-2) u+referenceRowMass (-1) u+
      referenceRowMass 0 u+referenceRowMass 1 u+referenceRowMass 2 u) ≤
      (inner ℂ (-sourceReferenceSign u) ((retainedPencil e β actualCrossing).adjoint u)).im := by
  rw [sourceReferenceSign_adjoint_im]
  simpa only [referenceRowMass_sign] using retainedPencil_signed_sixRows e β (sourceReferenceSign u)

theorem retainedPencil_adjoint_signed_tenRows (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    (1/20:ℝ)*(referenceRowMass (-5) u+referenceRowMass (-4) u+referenceRowMass (-3) u+
      referenceRowMass (-2) u+referenceRowMass (-1) u+referenceRowMass 0 u+
      referenceRowMass 1 u+referenceRowMass 2 u+referenceRowMass 3 u+referenceRowMass 4 u) ≤
      (inner ℂ (-sourceReferenceSign u) ((retainedPencil e β actualCrossing).adjoint u)).im := by
  rw [sourceReferenceSign_adjoint_im]
  simpa only [referenceRowMass_sign] using retainedPencil_signed_tenRows e β (sourceReferenceSign u)

private theorem graph_eq_zero_of_norm_sq_le_zero (v : formGraph 0)
    (hv : ‖formGraphValue 0 v‖^2 ≤ 0) : v = 0 := by
  have hNorm := le_antisymm hv (sq_nonneg _)
  have hValue : formGraphValue 0 v = 0 := by
    apply norm_eq_zero.mp
    rw [pow_two] at hNorm
    exact (mul_eq_zero.mp hNorm).elim id id
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [hValue,map_zero]

/-- Vanishing of the retained weak pencil forces all ten boundary
rows, then each of the four physical graph blocks, to vanish. -/
theorem retainedPencil_actualCrossing_injective (e : ℝ) (β : TransversePhase) :
    Function.Injective (retainedPencil e β actualCrossing) := by
  apply (injective_iff_map_eq_zero (retainedPencil e β actualCrossing)).mpr
  intro u hdu
  have hT := retainedPencil_signed_tenRows e β u
  rw [hdu,inner_zero_right,Complex.zero_im] at hT
  have hm (r : ℤ) : 0 ≤ referenceRowMass r u := rowMass_nonneg r u
  have hCost0 : 0 ≤ (inner ℂ (formGraphValue 0 (sourceReferenceSign u))
      (restoredMeanLinks (formGraphValue 0 u))).im := by
    linarith only [hT,signedRestoredCosts u,hm (-5),hm (-4),hm (-3),hm (-2),hm (-1),
      hm 0,hm 1,hm 2,hm 3,hm 4]
  have hSum := signedReferenceIm_eq e β u
  dsimp only at hSum
  rw [hdu,inner_zero_right,Complex.zero_im] at hSum
  have hNeg := signedNeg_firstFour e β u
  have hPos := normalizedPencil_positiveOuter_strict e β _ (sourceReferenceProjection_positive_support u)
  have hC1 := signedCenter_neg e β u
  have hC2 := signedCenter_zero e β u
  rw [← centerRowMass_neg] at hC1
  rw [← centerRowMass_zero] at hC2
  have hz0 : sourceReferenceProjection 0 u = 0 := graph_eq_zero_of_norm_sq_le_zero _ (by
    linarith only [hSum,hCost0,hNeg,hPos,hC1,hC2,hm (-5),hm (-4),hm (-3),hm (-2),
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 1 u)‖,
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 2 u)‖,
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 3 u)‖])
  have hz1 : sourceReferenceProjection 1 u = 0 := graph_eq_zero_of_norm_sq_le_zero _ (by
    linarith only [hSum,hCost0,hNeg,hPos,hC1,hC2,hm (-5),hm (-4),hm (-3),hm (-2),
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 0 u)‖,
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 2 u)‖,
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 3 u)‖])
  have hz2 : sourceReferenceProjection 2 u = 0 := graph_eq_zero_of_norm_sq_le_zero _ (by
    linarith only [hSum,hCost0,hNeg,hPos,hC1,hC2,hm (-5),hm (-4),hm (-3),hm (-2),
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 0 u)‖,
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 1 u)‖,
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 3 u)‖])
  have hz3 : sourceReferenceProjection 3 u = 0 := graph_eq_zero_of_norm_sq_le_zero _ (by
    linarith only [hSum,hCost0,hNeg,hPos,hC1,hC2,hm (-5),hm (-4),hm (-3),hm (-2),
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 0 u)‖,
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 1 u)‖,
      sq_nonneg ‖formGraphValue 0 (sourceReferenceProjection 2 u)‖])
  have hz (j : Fin 4) : sourceReferenceProjection j u = 0 := by
    fin_cases j
    exacts [hz0,hz1,hz2,hz3]
  simpa only [hz,Finset.sum_const_zero] using (sum_sourceReferenceProjection u).symm

end PeriodicAcoustic.Class56
