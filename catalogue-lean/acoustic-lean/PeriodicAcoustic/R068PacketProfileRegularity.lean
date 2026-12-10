import PeriodicAcoustic.R068PacketLowerRows
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Compact smooth packets make the coordinate residual profiles square-integrable. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PeriodicAcoustic.Remark068

theorem smooth_planar_directional_derivative {χ : LocalPlane → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (v : LocalPlane) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ χ x v) :=
  (hχ.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_semiclassicalMomentum {χ : LocalPlane → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (h : ℝ) (v : LocalPlane) :
    ContDiff ℝ ∞ (semiclassicalMomentum h v χ) :=
  contDiff_const.mul (smooth_planar_directional_derivative hχ v)

theorem hasCompactSupport_semiclassicalMomentum {χ : LocalPlane → ℂ}
    (hχ : HasCompactSupport χ) (h : ℝ) (v : LocalPlane) :
    HasCompactSupport (semiclassicalMomentum h v χ) := by
  unfold semiclassicalMomentum
  exact (hχ.fderiv_apply ℝ v).mul_left (f := fun _ => -Complex.I * (h : ℂ))

theorem integrable_sq_norm_of_compact_planar_profile
    (μ : Measure LocalPlane) [μ.IsAddHaarMeasure] {χ : LocalPlane → ℂ}
    (hχ : Continuous χ) (hSupp : HasCompactSupport χ) : Integrable (fun x => ‖χ x‖ ^ 2) μ := by
  apply (hχ.norm.pow 2).integrable_of_hasCompactSupport
  refine hSupp.mono' ?_
  intro x hx
  apply subset_closure
  contrapose! hx
  apply Function.notMem_support.mpr
  change ‖χ x‖ ^ 2 = 0
  simp [Function.notMem_support.mp hx]

theorem integrable_sq_norm_principalPacketProfiles
    (μ : Measure LocalPlane) [μ.IsAddHaarMeasure] {χ : LocalPlane → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hSupp : HasCompactSupport χ) (v w : LocalPlane) :
    ∀ j, Integrable (fun x => ‖principalPacketProfiles χ v w j x‖ ^ 2) μ := by
  intro j
  have hV := smooth_planar_directional_derivative hχ v
  have hW := smooth_planar_directional_derivative hχ w
  have hWV := smooth_planar_directional_derivative hW v
  fin_cases j
  · exact integrable_sq_norm_of_compact_planar_profile μ hχ.continuous hSupp
  · exact integrable_sq_norm_of_compact_planar_profile μ hW.continuous (hSupp.fderiv_apply ℝ w)
  · exact integrable_sq_norm_of_compact_planar_profile μ hV.continuous (hSupp.fderiv_apply ℝ v)
  · exact integrable_sq_norm_of_compact_planar_profile μ hWV.continuous
      ((hSupp.fderiv_apply ℝ w).fderiv_apply ℝ v)

theorem integrable_sq_norm_lowerPacketProfiles
    (μ : Measure LocalPlane) [μ.IsAddHaarMeasure] {χ : LocalPlane → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hSupp : HasCompactSupport χ) (v : LocalPlane) :
    ∀ j, Integrable (fun x => ‖lowerPacketProfiles χ v j x‖ ^ 2) μ := by
  intro j
  fin_cases j
  · exact integrable_sq_norm_of_compact_planar_profile μ hχ.continuous hSupp
  · exact integrable_sq_norm_of_compact_planar_profile μ
      (smooth_planar_directional_derivative hχ v).continuous (hSupp.fderiv_apply ℝ v)

end PeriodicAcoustic.Remark068
