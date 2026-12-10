import PeriodicAcoustic.Class59SignedMomentum
import PeriodicAcoustic.Class49RawSignPhysical
import PeriodicAcoustic.Class38BridgeSliceEntries
import PeriodicAcoustic.Class38FiniteHopOperator

/-! The actual weak pencil's polarized signed entry is the literal
transverse slice multiplier, with the normalized axial row factor. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class59

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private def transverseIdentity (_ : Class43.TransverseCell) : Fin 2 → Fin 2 → ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

private theorem transverseIdentity_symm (y : Class43.TransverseCell) (i j : Fin 2) :
    transverseIdentity y i j = transverseIdentity y j i := by
  simp only [transverseIdentity,Matrix.one_apply,eq_comm (a := i) (b := j)]

private def physicalTransverse (β : Class59.TransversePhase) : Class43.TransversePhase :=
  fun j => 2*Real.pi*β j

private theorem normalizedPhase_eq_linked (β : Class59.TransversePhase) :
    normalizedPhase β =
      alignedShift (linkedPhase (physicalTransverse β) 0 0) (linkedDirection 0)
        (normalizedPhase β 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [alignedShift,linkedPhase,linkedDirection]
  · simp [normalizedPhase,alignedShift,linkedPhase,linkedDirection,physicalTransverse]

private theorem stationary_eq_tensor : stationaryField Class49.alpha transverseIdentity 0 =
    Class49.tensor.field :=
  Class49.rawSign_tensor_stationary.symm

private theorem stationary_bounded : BoundedField (stationaryField Class49.alpha transverseIdentity 0) :=
  stationary_eq_tensor.symm ▸ Class49.tensor.boundedField

private theorem reference_bounded : BoundedField (stationaryField 0 transverseIdentity 0) :=
  continuous_boundedField (stationaryField_continuous 0 transverseIdentity 0 continuous_const (fun _ _ => continuous_const))

private def referencePencil (e : ℝ) (β : Class59.TransversePhase) : formGraph 0 →L[ℂ] formGraph 0 :=
  formPencil (stationaryField 0 transverseIdentity 0) reference_bounded
    (Class56.physicalScale*e) (linkedPhase (physicalTransverse β) 0 0)

private theorem axialHopMomentum_normalized (β : Class59.TransversePhase) (r m : ℤ) :
    axialHopMomentum (normalizedPhase β 0) r m =
      (Class56.physicalScale : ℂ)*(normalizedAxialMomentum r*normalizedAxialMomentum m) := by
  simp [axialHopMomentum,normalizedPhase,normalizedAxialMomentum,Class56.physicalScale]
  ring

/-- The physical transverse pairing of the two axial slices. -/
def axialMaterialSlicePair (r m : ℤ) (v u : formGraph 0) : ℂ :=
  ∫ y : Class43.TransverseCell, Class37.axialSliceFourierCoeff Class49.alpha y (r-m)*
    (conj (transverseSectorForcing r (formGraphValue 0 v) y)*
      transverseSectorForcing m (formGraphValue 0 u) y)

private theorem axialMaterialSlicePair_conj (r m : ℤ) (v u : formGraph 0) :
    conj (axialMaterialSlicePair m r u v) = axialMaterialSlicePair r m v u := by
  unfold axialMaterialSlicePair
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  simp only [map_mul,Complex.conj_conj,← axialSliceFourierCoeff_neg,neg_sub]
  ring

private theorem projectedAxialPair (β : Class59.TransversePhase) (r m : ℤ) (v u : formGraph 0) :
    inner ℂ (axialShiftedMomentum (conj (normalizedPhase β 0)) (axialProjection r v))
        (axialProfileMultiplier Class49.alpha Class49.rawSign_alpha_continuous
          (axialShiftedMomentum (normalizedPhase β 0) (axialProjection m u))) =
      (Class56.physicalScale : ℂ)*(normalizedAxialMomentum r*normalizedAxialMomentum m) *
        axialMaterialSlicePair r m v u := by
  have hHop : inner ℂ (formGraphValue 0 v)
      (finiteAxialHop Class49.alpha Class49.rawSign_alpha_continuous (normalizedPhase β 0) r m
        (formGraphValue 0 u)) =
      (Class56.physicalScale : ℂ)*(normalizedAxialMomentum r*normalizedAxialMomentum m) *
        axialMaterialSlicePair r m v u := by
    rw [finiteAxialHop_pair_eq_slice,axialHopMomentum_normalized]
    rfl
  rw [← hHop,axialShiftedMomentum_axialProjection,axialShiftedMomentum_axialProjection,
    map_smul,inner_smul_left,inner_smul_right,finiteAxialHop,smul_apply,inner_smul_right,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← axialL2Projection_inner,
    axialProjection_value,axialProjection_value]
  simp only [axialHopMomentum,map_add,Complex.conj_ofReal,Complex.conj_conj]
  ring

private theorem normalizedProjectedPair (e : ℝ) (β : Class59.TransversePhase)
    (r m : ℤ) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (normalizedPencil e β (axialProjection m u)) =
      (Class56.physicalScale : ℂ)⁻¹ *
        inner ℂ (axialProjection r v) (referencePencil e β (axialProjection m u)) +
      (normalizedAxialMomentum r*normalizedAxialMomentum m)*axialMaterialSlicePair r m v u := by
  have field_congr {A B : Field} (h : A = B) (hA : BoundedField A) (hB : BoundedField B) :
      complexFormPencil A hA = complexFormPencil B hB := by
    subst B
    rfl
  have hTensor := field_congr stationary_eq_tensor.symm Class49.tensor.boundedField stationary_bounded
  have hScale : (Class56.physicalScale : ℂ) ≠ 0 := by exact_mod_cast Class56.physicalScale_pos.ne'
  unfold normalizedPencil
  rw [smul_apply,inner_smul_right,hTensor]
  nth_rw 1 [normalizedPhase_eq_linked β]
  rw [stationaryField_linkedPencil_axial_split Class49.alpha Class49.rawSign_alpha_continuous
    transverseIdentity transverseIdentity_symm (physicalTransverse β) 0 stationary_bounded reference_bounded,
    projectedAxialPair,mul_add]
  change _ +
    (Class56.physicalScale : ℂ)⁻¹*((Class56.physicalScale : ℂ)*
      (normalizedAxialMomentum r*normalizedAxialMomentum m)*axialMaterialSlicePair r m v u) = _
  rw [mul_assoc,inv_mul_cancel_left₀ hScale]
  rfl

private theorem referencePair_sign_conj (e : ℝ) (β : Class59.TransversePhase)
    (r m : ℤ) (v u : formGraph 0) :
    (axialSign r : ℂ)*inner ℂ (axialProjection r v) (referencePencil e β (axialProjection m u)) =
      (axialSign m : ℂ)*conj (inner ℂ (axialProjection m u) (referencePencil e β (axialProjection r v))) := by
  by_cases h : r = m
  · subst m
    have hSym := Inertia.formPencil_symmetric _ reference_bounded
      (stationaryField_symmetric 0 transverseIdentity 0 transverseIdentity_symm)
      (Class56.physicalScale*e) (linkedPhase (physicalTransverse β) 0 0)
    unfold referencePencil
    rw [inner_conj_symm]
    exact congrArg (fun z : ℂ => (axialSign r : ℂ)*z) (hSym (axialProjection r v) (axialProjection r u)).symm
  · have hZero (r m : ℤ) (h : r ≠ m) (v u : formGraph 0) :
        inner ℂ (axialProjection r v) (referencePencil e β (axialProjection m u)) = 0 :=
      transverseReference_pairing_eq_zero_of_disjoint_axialSupport transverseIdentity 0 reference_bounded
        (Class56.physicalScale*e) (linkedPhase (physicalTransverse β) 0 0)
        (by rwa [Set.disjoint_singleton]) (axialProjection_supported r v) (axialProjection_supported m u)
    rw [hZero r m h,hZero m r (Ne.symm h),map_zero,mul_zero,mul_zero]

/-- Exact normalized divided signed entry, including the diagonal.
The transverse kinetic operator and energy cancel in the polarization. -/
theorem normalizedPencil_signed_projectedPair_eq (e : ℝ) (β : Class59.TransversePhase)
    (r m : ℤ) (v u : formGraph 0) :
    ((axialSign r : ℂ)*inner ℂ (axialProjection r v) (normalizedPencil e β (axialProjection m u)) -
      (axialSign m : ℂ)*conj (inner ℂ (axialProjection m u) (normalizedPencil e β (axialProjection r v)))) /
        (2*(theta : ℂ)*Complex.I) =
      signedMomentumFactor r m*axialMaterialSlicePair r m v u := by
  rw [normalizedProjectedPair,normalizedProjectedPair]
  simp only [map_add,map_mul,map_inv₀,Complex.conj_ofReal,axialMaterialSlicePair_conj]
  unfold signedMomentumFactor
  rw [div_mul_eq_mul_div]
  congr 1
  have h := congrArg (fun z : ℂ => (Class56.physicalScale : ℂ)⁻¹*z)
    (referencePair_sign_conj e β r m v u)
  linear_combination h

end PeriodicAcoustic.Class59
