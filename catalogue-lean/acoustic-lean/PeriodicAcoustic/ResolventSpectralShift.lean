import PeriodicAcoustic.ResolventSpectralAtom
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Translation of scalar spectral measures and the projection formula for
their mass at an arbitrary real singleton. -/

noncomputable section

open Set MeasureTheory
open scoped CompactlySupported ENNReal InnerProductSpace

namespace PeriodicAcoustic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Shifting the origin of the spectral parameter to `r`. -/
def spectralShift (T : H →L[ℂ] H) (r : ℝ) : H →L[ℂ] H :=
  T - algebraMap ℝ (H →L[ℂ] H) r

theorem isSelfAdjoint_spectralShift {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (r : ℝ) :
    IsSelfAdjoint (spectralShift T r) :=
  hT.sub ((IsSelfAdjoint.all r).algebraMap (H →L[ℂ] H))

omit [CompleteSpace H] in
theorem spectralShift_apply (T : H →L[ℂ] H) (r : ℝ) (x : H) :
    spectralShift T r x = T x - (r : ℂ) • x := by
  rw [spectralShift, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The scalar spectral measure of the shifted operator is the translated
scalar spectral measure of the original operator. -/
theorem scalarSpectralMeasure_spectralShift (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (v : H) (r : ℝ) :
    scalarSpectralMeasure (spectralShift T r) (isSelfAdjoint_spectralShift hT r) v =
      (scalarSpectralMeasure T hT v).map (fun t => t - r) := by
  have htrans : Continuous (fun t : ℝ => t - r) := continuous_id.sub continuous_const
  let μ := scalarSpectralMeasure T hT v
  let ν := scalarSpectralMeasure (spectralShift T r) (isSelfAdjoint_spectralShift hT r) v
  have : μ.InnerRegularCompactLTTop := by
    unfold μ scalarSpectralMeasure
    exact Measure.InnerRegularCompactLTTop.map_of_continuous continuous_subtype_val
  have : ν.InnerRegularCompactLTTop := by
    unfold ν scalarSpectralMeasure
    exact Measure.InnerRegularCompactLTTop.map_of_continuous continuous_subtype_val
  have : (μ.map (fun t => t-r)).InnerRegularCompactLTTop :=
    Measure.InnerRegularCompactLTTop.map_of_continuous htrans
  change ν = μ.map _
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hshift : cfc (fun t : ℝ => t - r) T = spectralShift T r := by
    rw [cfc_sub (fun t : ℝ => t) (fun _ => r) T continuous_id.continuousOn
      continuous_const.continuousOn, cfc_id' ℝ T hT, cfc_const r T hT]
    rfl
  have hf : Continuous (fun t : ℝ => f t) := f.continuous
  rw [integral_map htrans.aemeasurable hf.aestronglyMeasurable]
  have hleft := integral_scalarSpectralMeasure (spectralShift T r)
    (isSelfAdjoint_spectralShift hT r) v f f.continuous
  have hright := integral_scalarSpectralMeasure T hT v (f ∘ (fun t => t - r))
    (f.continuous.comp htrans)
  rw [cfc_comp f (fun t => t-r) T hT f.continuous.continuousOn htrans.continuousOn, hshift] at hright
  exact hleft.trans hright.symm

/-- A scalar singleton weight is the squared norm of the projection onto its
eigenspace. -/
theorem scalarSpectralMeasure_singleton_real (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (v : H) (r : ℝ) :
    (scalarSpectralMeasure T hT v).real {r} = ‖kernelProjection (spectralShift T r) v‖ ^ 2 := by
  have hz := scalarSpectralMeasure_zero_real (spectralShift T r)
    (isSelfAdjoint_spectralShift hT r) v
  have hpre : (fun t : ℝ => t-r) ⁻¹' {0} = {r} := by ext t; simp [sub_eq_zero]
  have hm : Measurable (fun t : ℝ => t - r) := measurable_id.sub_const r
  rw [scalarSpectralMeasure_spectralShift T hT v r, measureReal_def,
    Measure.map_apply hm (measurableSet_singleton 0), hpre] at hz
  rw [measureReal_def, hz, kernelProjection]
  let _ := (spectralShift T r).isClosed_ker.completeSpace_coe
  rw [← inner_conj_symm v, Complex.conj_re]
  exact (spectralShift T r).ker.re_inner_starProjection_eq_normSq v

theorem scalarSpectralMeasure_singleton (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (v : H) (r : ℝ) :
    scalarSpectralMeasure T hT v {r} =
      ENNReal.ofReal (‖kernelProjection (spectralShift T r) v‖ ^ 2) := by
  rw [← scalarSpectralMeasure_singleton_real T hT v r, ofReal_measureReal]

end PeriodicAcoustic
