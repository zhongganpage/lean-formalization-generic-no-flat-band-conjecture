import PeriodicAcoustic.Class38BridgeNorm
import PeriodicAcoustic.Class37CentralSectorGauge

/-! Transporting the physical L² shell at axial label zero into either
axial bridge row, with an orthogonal direct-sum bound. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem cellValues_ext {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem characterL2Mul_neg_inverse (J : Index) (f : CellL2) :
    characterL2Mul J (characterL2Mul (-J) f) = f := by
  apply cellValues_ext
  intro n
  rw [characterL2Mul_coeff,characterL2Mul_coeff,sub_neg_eq_add,sub_add_cancel]

private theorem characterL2Mul_adjoint_eq_neg (J : Index) :
    (characterL2Mul J).adjoint = characterL2Mul (-J) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  have h := axialGauge_charMul_inner J (characterL2Mul (-J) f) g
  change inner ℂ (characterL2Mul J (characterL2Mul (-J) f)) (characterL2Mul J g) = _ at h
  rw [characterL2Mul_neg_inverse] at h
  exact h.symm

private theorem characterL2Mul_norm (J : Index) (f : CellL2) :
    ‖characterL2Mul J f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg (fun z : ℂ => z.re) (axialGauge_charMul_inner J f f)

private theorem axialL2Projection_adjoint_eq (r : ℤ) :
    (axialL2Projection r).adjoint = axialL2Projection r := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (axialL2Projection_inner r)

/-- Retain axial label `r` and move it to axial label zero by a character. -/
def axialTraceToZero (r : ℤ) : CellL2 →L[ℂ] CellL2 :=
  (characterL2Mul (-axialSectorCharacter r)).comp (axialL2Projection r)

theorem axialTraceToZero_eq_transverseSectorForcing (r : ℤ) (f : CellL2) :
    axialTraceToZero r f = transverseL2Lift (transverseSectorForcing r f) :=
  (transverseL2Lift_sectorForcing r f).symm

theorem axialTraceToZero_adjoint (r : ℤ) :
    (axialTraceToZero r).adjoint =
      (axialL2Projection r).comp (characterL2Mul (axialSectorCharacter r)) := by
  rw [axialTraceToZero,ContinuousLinearMap.adjoint_comp,axialL2Projection_adjoint_eq,
    characterL2Mul_adjoint_eq_neg,neg_neg]

theorem axialTraceToZero_norm (r : ℤ) (f : CellL2) :
    ‖axialTraceToZero r f‖ = ‖axialL2Projection r f‖ :=
  characterL2Mul_norm _ _

theorem axialTraceToZero_adjoint_norm_le (r : ℤ) (f : CellL2) :
    ‖(axialTraceToZero r).adjoint f‖ ≤ ‖f‖ := by
  rw [axialTraceToZero_adjoint,ContinuousLinearMap.comp_apply,← characterL2Mul_norm (axialSectorCharacter r) f]
  exact axialL2Projection_norm_le _ _

theorem axialTraceToZero_eq_transverseSectorRestriction
    (b c : TransversePhase) (r : ℤ) (v : FormVector (linkedPhase b c 0)) :
    axialTraceToZero r v.val = transverseL2Lift (transverseSectorRestriction b c r v).val := by
  change axialTraceToZero r v.val = (transverseFormLift _ (transverseSectorRestriction b c r v)).val
  rw [transverseFormLift_sectorRestriction,shiftedAxialGauge_value,axialFormProjection_value]
  rfl

theorem axialTraceToZero_adjoint_apply_apply (r : ℤ) (f : CellL2) :
    (axialTraceToZero r).adjoint (axialTraceToZero r f) = axialL2Projection r f := by
  rw [axialTraceToZero_adjoint,axialTraceToZero,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,characterL2Mul_neg_inverse,axialL2Projection_idempotent]

theorem axialTraceToZero_apply_adjoint_apply (r : ℤ) (f : CellL2) :
    axialTraceToZero r ((axialTraceToZero r).adjoint f) = axialL2Projection 0 f := by
  rw [axialTraceToZero_adjoint,axialTraceToZero,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,axialL2Projection_idempotent]
  apply cellValues_ext
  intro n
  rw [characterL2Mul_coeff,axialL2Projection_coeff,characterL2Mul_coeff,axialL2Projection_coeff,
    sub_neg_eq_add,add_sub_cancel_right]
  simp [Pi.add_apply,axialSectorCharacter]

theorem axialTraceToZero_of_same_row (r : ℤ) (f : CellL2) :
    axialTraceToZero r (axialL2Projection r f) = axialTraceToZero r f := by
  rw [axialTraceToZero,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    axialL2Projection_idempotent]

theorem axialTraceToZero_of_other_row {r m : ℤ} (hr : r ≠ m) (f : CellL2) :
    axialTraceToZero r (axialL2Projection m f) = 0 := by
  rw [axialTraceToZero,ContinuousLinearMap.comp_apply,axialL2Projection_orthogonal hr,map_zero]

theorem axialTraceToZero_apply_other_adjoint {r m : ℤ} (hr : r ≠ m) (f : CellL2) :
    axialTraceToZero r ((axialTraceToZero m).adjoint f) = 0 := by
  rw [axialTraceToZero_adjoint,ContinuousLinearMap.comp_apply,axialTraceToZero_of_other_row hr]

theorem axialL2Projection_zero_eq_passiveMean : axialL2Projection 0 = passiveMeanL2 {0} := by
  ext f : 1
  apply cellValues_ext
  intro n
  simp only [axialL2Projection_coeff,passiveMeanL2_coeff,passiveMeanMode_axial_iff]

/-- Pull back the two padded shell operators to their physical bridge rows. -/
def degreeTwoPaddedShellProjection (Qplus Qminus : CellL2 →L[ℂ] CellL2) : CellL2 →L[ℂ] CellL2 :=
  (axialTraceToZero 1).adjoint.comp (Qplus.comp (axialTraceToZero 1)) +
  (axialTraceToZero (-1)).adjoint.comp (Qminus.comp (axialTraceToZero (-1)))

theorem axialL2Projection_degreeTwoPaddedShellProjection (Q : ℤ → CellL2 →L[ℂ] CellL2)
    {r : ℤ} (hr : r = -1 ∨ r = 1) (f : CellL2) :
    axialL2Projection r (degreeTwoPaddedShellProjection (Q 1) (Q (-1)) f) =
      (axialTraceToZero r).adjoint (Q r (axialTraceToZero r f)) := by
  rcases hr with rfl | rfl
  · simp only [degreeTwoPaddedShellProjection,add_apply,ContinuousLinearMap.comp_apply,
      axialTraceToZero_adjoint,map_add,axialL2Projection_idempotent,
      axialL2Projection_orthogonal (by decide : (-1 : ℤ) ≠ 1),zero_add]
  · simp only [degreeTwoPaddedShellProjection,add_apply,ContinuousLinearMap.comp_apply,
      axialTraceToZero_adjoint,map_add,axialL2Projection_idempotent,
      axialL2Projection_orthogonal (by decide : (1 : ℤ) ≠ -1),add_zero]

theorem degreeTwoAxialBridgeTrace_degreeTwoPaddedShellProjection (Qplus Qminus : CellL2 →L[ℂ] CellL2)
    (f : CellL2) : degreeTwoAxialBridgeTrace (degreeTwoPaddedShellProjection Qplus Qminus f) =
      degreeTwoPaddedShellProjection Qplus Qminus f := by
  let Q : ℤ → CellL2 →L[ℂ] CellL2 := fun r => if r = 1 then Qplus else Qminus
  have hp : Q 1 = Qplus := by simp [Q]
  have hm : Q (-1) = Qminus := by simp [Q]
  rw [← hp,← hm,degreeTwoAxialBridgeTrace_eq_sum,add_apply,
    axialL2Projection_degreeTwoPaddedShellProjection Q (Or.inr rfl),
    axialL2Projection_degreeTwoPaddedShellProjection Q (Or.inl rfl)]
  rfl

theorem axialTraceToZero_degreeTwoPaddedShellProjection (Q : ℤ → CellL2 →L[ℂ] CellL2)
    {r : ℤ} (hr : r = -1 ∨ r = 1) (hQ : ∀ f, axialL2Projection 0 (Q r f) = Q r f) (f : CellL2) :
    axialTraceToZero r (degreeTwoPaddedShellProjection (Q 1) (Q (-1)) f) = Q r (axialTraceToZero r f) := by
  rcases hr with rfl | rfl
  · simp only [degreeTwoPaddedShellProjection,add_apply,ContinuousLinearMap.comp_apply,map_add,
      axialTraceToZero_apply_other_adjoint (by decide : (-1 : ℤ) ≠ 1),
      axialTraceToZero_apply_adjoint_apply,hQ,zero_add]
  · simp only [degreeTwoPaddedShellProjection,add_apply,ContinuousLinearMap.comp_apply,map_add,
      axialTraceToZero_apply_other_adjoint (by decide : (1 : ℤ) ≠ -1),
      axialTraceToZero_apply_adjoint_apply,hQ,add_zero]

theorem degreeTwoPaddedShellProjection_complement_row (Q : ℤ → CellL2 →L[ℂ] CellL2)
    {r : ℤ} (hr : r = -1 ∨ r = 1) (f : CellL2) :
    (1-degreeTwoPaddedShellProjection (Q 1) (Q (-1))) (axialL2Projection r f) =
      (axialTraceToZero r).adjoint ((1-Q r) (axialTraceToZero r f)) := by
  rcases hr with rfl | rfl
  · simp only [sub_apply,one_apply_eq_self,degreeTwoPaddedShellProjection,add_apply,
      ContinuousLinearMap.comp_apply,axialTraceToZero_of_same_row,
      axialTraceToZero_of_other_row (by decide : (1 : ℤ) ≠ -1),map_zero,zero_add,map_sub,
      axialTraceToZero_adjoint_apply_apply]
  · simp only [sub_apply,one_apply_eq_self,degreeTwoPaddedShellProjection,add_apply,
      ContinuousLinearMap.comp_apply,axialTraceToZero_of_same_row,
      axialTraceToZero_of_other_row (by decide : (-1 : ℤ) ≠ 1),map_zero,add_zero,map_sub,
      axialTraceToZero_adjoint_apply_apply]

theorem degreeTwoPaddedShellProjection_adjoint (Qplus Qminus : CellL2 →L[ℂ] CellL2)
    (hp : Qplus.adjoint = Qplus) (hm : Qminus.adjoint = Qminus) :
    (degreeTwoPaddedShellProjection Qplus Qminus).adjoint = degreeTwoPaddedShellProjection Qplus Qminus := by
  rw [degreeTwoPaddedShellProjection,map_add]
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,hp,hm,
    ContinuousLinearMap.comp_assoc]

theorem degreeTwoPaddedShellProjection_norm_le (Qplus Qminus : CellL2 →L[ℂ] CellL2)
    (hp : ‖Qplus‖ ≤ 1) (hm : ‖Qminus‖ ≤ 1) :
    ‖degreeTwoPaddedShellProjection Qplus Qminus‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have hrow (Q : CellL2 →L[ℂ] CellL2) (hQ : ‖Q‖ ≤ 1) (r : ℤ) :
      ‖axialL2Projection r (characterL2Mul (axialSectorCharacter r) (Q (axialTraceToZero r f)))‖ ≤
        ‖axialL2Projection r f‖ := by
    calc
      _ ≤ ‖characterL2Mul (axialSectorCharacter r) (Q (axialTraceToZero r f))‖ :=
        axialL2Projection_norm_le _ _
      _ = ‖Q (axialTraceToZero r f)‖ := characterL2Mul_norm _ _
      _ ≤ ‖Q‖ * ‖axialTraceToZero r f‖ := Q.le_opNorm _
      _ ≤ ‖axialTraceToZero r f‖ := by simpa using mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
      _ = _ := axialTraceToZero_norm _ _
  rw [one_mul,degreeTwoPaddedShellProjection,add_apply,axialTraceToZero_adjoint,axialTraceToZero_adjoint]
  simp only [ContinuousLinearMap.comp_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [axialPair_normSq]
  calc
    _ ≤ ‖axialL2Projection 1 f‖^2 + ‖axialL2Projection (-1) f‖^2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hrow Qplus hp 1) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hrow Qminus hm (-1)) 2)
    _ = ‖degreeTwoAxialBridgeTrace f‖^2 := by
      rw [degreeTwoAxialBridgeTrace_eq_sum,add_apply,axialPair_normSq]
    _ ≤ ‖f‖^2 := pow_le_pow_left₀ (norm_nonneg _) (by
      have hh := (degreeTwoAxialBridgeTrace.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right degreeTwoAxialBridgeTrace_norm_le (norm_nonneg f))
      rwa [one_mul] at hh) 2

end PeriodicAcoustic.Class38
