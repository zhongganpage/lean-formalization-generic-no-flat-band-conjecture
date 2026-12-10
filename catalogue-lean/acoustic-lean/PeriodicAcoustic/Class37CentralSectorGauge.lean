import PeriodicAcoustic.Class43ShiftedSectors
import PeriodicAcoustic.Class43EllipseCounting
import PeriodicAcoustic.Class35TransverseFibre

/-! The inverse sector gauge maps every transverse weak test to a physical
axial sector. The two-dimensional restriction preserves its physical
pairings and norms. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The lattice character whose only nonzero coordinate can be axial. -/
def axialSectorCharacter (r : ℤ) : Index := Fin.cases r (fun _ => 0)

private theorem sector_l2_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem charMul_neg_charMul (J : Index) (f : CellL2) :
    charMul (-J) (charMul J f) = f := by
  apply sector_l2_ext
  intro n
  rw [charMul_coeff,charMul_coeff,sub_neg_eq_add,add_sub_cancel_right]

private theorem norm_charMul_eq (J : Index) (f : CellL2) : ‖charMul J f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ),axialGauge_charMul_inner]

private def characterFormTransfer {k l : Phase} (J : Index) (v : FormVector l) : FormVector k where
  val := charMul J v.val
  grad j := charMul J (v.grad j+((2*Real.pi*(J j : ℝ)+k j-l j : ℝ) : ℂ) • v.val)
  grad_coeff j n := by
    rw [charMul_coeff,charMul_coeff,← coefficientCLM_apply (n-J),map_add,map_smul]
    simp only [coefficientCLM_apply,smul_eq_mul,v.grad_coeff,← add_mul]
    congr 1
    simp only [momentum,Pi.sub_apply,Int.cast_sub]
    push_cast
    ring

/-- Lift a transverse test to the original three-dimensional fibre at
axial label `r`, including the effective horizontal phase. -/
def transverseSectorLift (b c : TransversePhase) (r : ℤ)
    (v : TransverseFormVector (shiftedTransversePhase b c r)) : FormVector (linkedPhase b c 0) :=
  characterFormTransfer (axialSectorCharacter r) (transverseFormLift _ v)

theorem transverseSectorLift_coeff_eq_zero (b c : TransversePhase) (r : ℤ)
    (v : TransverseFormVector (shiftedTransversePhase b c r)) (n : Index) (hn : n 0 ≠ r) :
    mFourierCoeff (transverseSectorLift b c r v).val n = 0 := by
  change mFourierCoeff (charMul (axialSectorCharacter r) (transverseL2Lift v.val)) n = 0
  rw [charMul_coeff]
  exact transverseL2Lift_coeff_off_axial_zero _ (by simpa [axialSectorCharacter,sub_eq_zero] using hn)

theorem axialFormProjection_transverseSectorLift (b c : TransversePhase) (r : ℤ)
    (v : TransverseFormVector (shiftedTransversePhase b c r)) :
    axialFormProjection r (transverseSectorLift b c r v) = transverseSectorLift b c r v := by
  apply formVector_eq_of_val_eq
  apply sector_l2_ext
  intro n
  rw [axialFormProjection_value,axialL2Projection_coeff]
  by_cases hn : n 0 = r
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn,transverseSectorLift_coeff_eq_zero b c r v n hn]

theorem shiftedAxialGauge_value (b c : TransversePhase) (r : ℤ)
    (u : FormVector (linkedPhase b c 0)) :
    (shiftedAxialGauge b c r u).val = charMul (-axialSectorCharacter r) (axialFormProjection r u).val := by
  have hJ : (Fin.cases (-r) (fun _ => 0) : Index) = -axialSectorCharacter r := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [axialSectorCharacter]
  change charMul (Fin.cases (-r) (fun _ => 0)) _ = _
  rw [hJ]

/-- Every transverse test lies in the image of the sector gauge. -/
theorem shiftedAxialGauge_transverseSectorLift (b c : TransversePhase) (r : ℤ)
    (v : TransverseFormVector (shiftedTransversePhase b c r)) :
    shiftedAxialGauge b c r (transverseSectorLift b c r v) = transverseFormLift _ v := by
  apply formVector_eq_of_val_eq
  rw [shiftedAxialGauge_value,axialFormProjection_transverseSectorLift]
  change charMul (-axialSectorCharacter r) (charMul (axialSectorCharacter r) (transverseL2Lift v.val)) = _
  exact charMul_neg_charMul _ _

/-- The transverse state obtained from a physical axial sector. -/
def transverseSectorRestriction (b c : TransversePhase) (r : ℤ)
    (u : FormVector (linkedPhase b c 0)) :
    TransverseFormVector (shiftedTransversePhase b c r) :=
  transverseFormRestriction _ (shiftedAxialGauge b c r u)

theorem transverseFormLift_sectorRestriction (b c : TransversePhase) (r : ℤ)
    (u : FormVector (linkedPhase b c 0)) :
    transverseFormLift _ (transverseSectorRestriction b c r u) = shiftedAxialGauge b c r u :=
  transverseFormLift_restriction _ _ (shiftedAxialGauge_coeff_eq_zero b c r u)

theorem norm_transverseSectorRestriction (b c : TransversePhase) (r : ℤ)
    (u : FormVector (linkedPhase b c 0)) :
    ‖(transverseSectorRestriction b c r u).val‖ = ‖(axialFormProjection r u).val‖ := by
  rw [← (transverseL2Lift.norm_map (transverseSectorRestriction b c r u).val)]
  change ‖(transverseFormLift _ (transverseSectorRestriction b c r u)).val‖ = _
  rw [transverseFormLift_sectorRestriction,shiftedAxialGauge_value,norm_charMul_eq]

/-- Transform the component of a physical forcing on axial label `r`. -/
def transverseSectorForcing (r : ℤ) (f : CellL2) : TransverseL2 :=
  transverseL2Restriction (charMul (-axialSectorCharacter r) (axialL2Projection r f))

theorem transverseL2Lift_sectorForcing (r : ℤ) (f : CellL2) :
    transverseL2Lift (transverseSectorForcing r f) = charMul (-axialSectorCharacter r) (axialL2Projection r f) := by
  apply transverseL2Lift_restriction
  intro n hn
  rw [charMul_coeff,axialL2Projection_coeff,ite_eq_right]
  simpa [axialSectorCharacter,sub_neg_eq_add] using hn

theorem norm_transverseSectorForcing (r : ℤ) (f : CellL2) :
    ‖transverseSectorForcing r f‖ = ‖axialL2Projection r f‖ := by
  rw [← transverseL2Lift.norm_map (transverseSectorForcing r f),transverseL2Lift_sectorForcing,norm_charMul_eq]

theorem transverseSectorLift_inner_forcing (b c : TransversePhase) (r : ℤ)
    (v : TransverseFormVector (shiftedTransversePhase b c r)) (f : CellL2) :
    inner ℂ (transverseSectorLift b c r v).val f = inner ℂ v.val (transverseSectorForcing r f) := by
  let z := transverseSectorLift b c r v
  have hz : axialL2Projection r z.val = z.val :=
    (axialFormProjection_value r z).symm.trans (congrArg FormVector.val (axialFormProjection_transverseSectorLift b c r v))
  change inner ℂ z.val f = _
  rw [← hz,axialL2Projection_inner]
  rw [← axialGauge_charMul_inner (-axialSectorCharacter r),← transverseL2Lift_sectorForcing]
  change inner ℂ (charMul (-axialSectorCharacter r) (charMul (axialSectorCharacter r)
    (transverseL2Lift v.val))) (transverseL2Lift (transverseSectorForcing r f)) = _
  rw [charMul_neg_charMul,transverseL2Lift.inner_map_map]

theorem transverseSectorLift_inner_state (b c : TransversePhase) (r : ℤ)
    (v : TransverseFormVector (shiftedTransversePhase b c r)) (u : FormVector (linkedPhase b c 0)) :
    inner ℂ (transverseSectorLift b c r v).val (axialFormProjection r u).val =
      inner ℂ v.val (transverseSectorRestriction b c r u).val := by
  rw [axialFormProjection_value,transverseSectorLift_inner_forcing]
  have h : transverseSectorForcing r (axialL2Projection r u.val) =
      (transverseSectorRestriction b c r u).val := by
    unfold transverseSectorForcing
    rw [axialL2Projection_idempotent]
    change _ = transverseL2Restriction (shiftedAxialGauge b c r u).val
    rw [shiftedAxialGauge_value,axialFormProjection_value]
  rw [h]

theorem transverseSectorLift_weakForm (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (b c : TransversePhase) (r : ℤ)
    (v : TransverseFormVector (shiftedTransversePhase b c r)) (u : FormVector (linkedPhase b c 0)) :
    weakForm (stationaryField 0 G c) (transverseSectorLift b c r v) (axialFormProjection r u) =
      transverseWeakForm G v (transverseSectorRestriction b c r u) := by
  have h := shiftedAxialGauge_horizontal_pairing G b c r (transverseSectorLift b c r v) u
  rw [axialFormProjection_transverseSectorLift,shiftedAxialGauge_transverseSectorLift,
    ← transverseFormLift_sectorRestriction,transverseWeakForm_lift G hG] at h
  exact h.symm

end PeriodicAcoustic.Class37
