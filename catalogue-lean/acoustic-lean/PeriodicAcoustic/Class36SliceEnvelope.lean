import PeriodicAcoustic.Class37AxialSliceBlock
import PeriodicAcoustic.Class43PeriodicShear

/-! The transverse supremum of an axial slice Fourier coefficient bounds
one physical multiplier block. A transverse shear preserves this supremum
exactly because it translates each axial circle by a fixed amount. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace
local instance sliceEnvelope_isAddHaarMeasure : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

/-- The supremum over transverse points of the absolute axial Fourier coefficient. -/
def axialSliceEnvelope (α : Cell → ℝ) (hα : Continuous α) (j : ℤ) : ℝ :=
  ‖(⟨fun y => axialSliceFourierCoeff α y j, axialSliceFourierCoeff_continuous α hα j⟩ :
    C(TransverseCell, ℂ))‖

theorem axialSliceEnvelope_nonneg (α : Cell → ℝ) (hα : Continuous α) (j : ℤ) :
    0 ≤ axialSliceEnvelope α hα j := norm_nonneg _

theorem axialSliceFourierCoeff_norm_le_envelope (α : Cell → ℝ) (hα : Continuous α)
    (y : TransverseCell) (j : ℤ) :
    ‖axialSliceFourierCoeff α y j‖ ≤ axialSliceEnvelope α hα j := by
  let f : C(TransverseCell, ℂ) := ⟨_, axialSliceFourierCoeff_continuous α hα j⟩
  exact f.norm_coe_le_norm y

/-- The physical multiplier block from axial label `m` to `r` is bounded
by the literal transverse supremum at their difference. -/
theorem axialProfileMultiplier_inner_le_axialSliceSup (α : Cell → ℝ) (hα : Continuous α)
    {r m : ℤ} {f g : CellL2} (hf : AxialL2SupportedOn ({r} : Set ℤ) f)
    (hg : AxialL2SupportedOn ({m} : Set ℤ) g) :
    ‖inner ℂ f (axialProfileMultiplier α hα g)‖ ≤
      axialSliceEnvelope α hα (r-m)*‖f‖*‖g‖ :=
  axialProfileMultiplier_inner_le_axialSliceEnvelope α hα (axialSliceEnvelope α hα)
    (axialSliceFourierCoeff_norm_le_envelope α hα) hf hg

private theorem shear_axialCirclePoint {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    (t : UnitAddCircle) (y : TransverseCell) :
    displacementMap (shearDisplacement ψ) (axialCirclePoint t y) =
      axialCirclePoint (t + (ψ (axialCirclePoint 0 y) : UnitAddCircle)) y := by
  have he : ψ (axialCirclePoint t y) = ψ (axialCirclePoint 0 y) := by
    apply hψ
    intro i hi
    rw [← Fin.succ_pred i hi]
    rfl
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [displacementMap, shearDisplacement, torusProjection, axialCirclePoint, he]
  · simp [displacementMap, shearDisplacement, torusProjection, axialCirclePoint]

private theorem fourier_axialPoint_add (j : ℤ) (t s : UnitAddCircle) :
    fourier j (t+s) = fourier j t * fourier j s := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Each axial Fourier coefficient picks up the matching unit character
of the transverse shear translation on its slice. -/
theorem transportedAxialProfile_axialSliceFourierCoeff (α : Cell → ℝ) {ψ : Cell → ℝ}
    (hψ : TransverseFunction ψ) (y : TransverseCell) (j : ℤ) :
    axialSliceFourierCoeff (transportedAxialProfile α ψ) y j =
      fourier j (ψ (axialCirclePoint 0 y) : UnitAddCircle) * axialSliceFourierCoeff α y j := by
  let s : UnitAddCircle := (ψ (axialCirclePoint 0 y) : UnitAddCircle)
  let F (t : UnitAddCircle) := fourier (-j) t * (α (axialCirclePoint t y) : ℂ)
  have hunit : fourier j s * fourier (-j) s = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  change (∫ t : UnitAddCircle, fourier (-j) t *
    (α (displacementMap (shearDisplacement ψ) (axialCirclePoint t y)) : ℂ)) =
      fourier j s * ∫ t : UnitAddCircle, F t
  rw [← integral_add_right_eq_self (μ := (volume : Measure UnitAddCircle)) F s, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change fourier (-j) t * (α (displacementMap (shearDisplacement ψ) (axialCirclePoint t y)) : ℂ) =
      fourier j s * F (t+s)
    rw [shear_axialCirclePoint hψ]
    change fourier (-j) t * (α (axialCirclePoint (t+s) y) : ℂ) = fourier j s * F (t+s)
    dsimp only [F]
    rw [fourier_axialPoint_add]
    calc
      _ = fourier (-j) t * (α (axialCirclePoint (t+s) y) : ℂ) * 1 := by rw [mul_one]
      _ = _ := by rw [← hunit]; ring

theorem transportedAxialProfile_axialSliceFourierCoeff_norm (α : Cell → ℝ)
    {ψ : Cell → ℝ} (hψ : TransverseFunction ψ) (y : TransverseCell) (j : ℤ) :
    ‖axialSliceFourierCoeff (transportedAxialProfile α ψ) y j‖ = ‖axialSliceFourierCoeff α y j‖ := by
  rw [transportedAxialProfile_axialSliceFourierCoeff α hψ, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

/-- The full axial slice supremum is exactly unchanged by any continuous
transverse shear for which the transported profile is continuous. -/
theorem transportedAxialProfile_axialSliceEnvelope (α : Cell → ℝ) (hα : Continuous α)
    {ψ : Cell → ℝ} (hψ : TransverseFunction ψ) (hγ : Continuous (transportedAxialProfile α ψ))
    (j : ℤ) : axialSliceEnvelope (transportedAxialProfile α ψ) hγ j = axialSliceEnvelope α hα j := by
  simp only [axialSliceEnvelope, ContinuousMap.norm_eq_iSup_norm, ContinuousMap.coe_mk,
    transportedAxialProfile_axialSliceFourierCoeff_norm α hψ]

/-- The physical multiplier in any constant-slope coordinates obeys the
same first-moment block envelope as the initial profile. -/
theorem transportedAxialProfile_inner_le_original_axialSliceEnvelope (α : Cell → ℝ)
    (hα : Continuous α) {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    (hγ : Continuous (transportedAxialProfile α ψ)) {r m : ℤ} {f g : CellL2}
    (hf : AxialL2SupportedOn ({r} : Set ℤ) f) (hg : AxialL2SupportedOn ({m} : Set ℤ) g) :
    ‖inner ℂ f (axialProfileMultiplier (transportedAxialProfile α ψ) hγ g)‖ ≤
      axialSliceEnvelope α hα (r-m)*‖f‖*‖g‖ := by
  simpa only [transportedAxialProfile_axialSliceEnvelope α hα hψ hγ] using
    axialProfileMultiplier_inner_le_axialSliceSup (transportedAxialProfile α ψ) hγ hf hg

end PeriodicAcoustic.Class37
