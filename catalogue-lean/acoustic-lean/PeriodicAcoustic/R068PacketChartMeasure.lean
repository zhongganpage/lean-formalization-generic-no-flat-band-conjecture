import PeriodicAcoustic.R068PacketChartSupport
import Mathlib.MeasureTheory.Function.L2Space

/-! Half-density normalization transfers the coordinate L² packet norm
to the actual positive manifold density. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace PeriodicAcoustic.Remark068

def inverseHalfDensity (ρ : LocalPlane → ℝ≥0) (u : LocalPlane → ℂ) (x : LocalPlane) : ℂ :=
  (Real.sqrt (ρ x : ℝ))⁻¹ • u x

private theorem inverseHalfDensity_norm_sq (ρ : LocalPlane → ℝ≥0) (u : LocalPlane → ℂ)
    (x : LocalPlane) (hρ : 0 < (ρ x : ℝ)) :
    (ρ x : ℝ) * ‖inverseHalfDensity ρ u x‖^2 = ‖u x‖^2 := by
  simp only [inverseHalfDensity,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hρ)),mul_pow,inv_pow,Real.sq_sqrt hρ.le]
  rw [← mul_assoc,mul_inv_cancel₀ hρ.ne',one_mul]

private theorem integral_sq_norm_extendChartPacket {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] (e : OpenPartialHomeomorph M LocalPlane)
    (μ : Measure M) (f : LocalPlane → ℂ) :
    (∫ x, ‖extendChartPacket e f x‖^2 ∂μ) =
      ∫ x : e.source, ‖f (e x)‖^2 ∂(Measure.comap Subtype.val μ) := by
  have hI : (fun x => ‖extendChartPacket e f x‖^2) =
      e.source.indicator (fun x => ‖f (e x)‖^2) := by
    funext x
    by_cases h : x ∈ e.source <;> simp [extendChartPacket,h]
  rw [hI,integral_indicator e.open_source.measurableSet,
    ← integral_subtype_comap e.open_source.measurableSet]

/-- Under the exact smooth density in a chart, multiplication by the
inverse half-density and extension by zero preserve the squared norm.
The same identity applies to any supported coordinate residual. -/
theorem integral_sq_norm_chart_halfDensity {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] (e : OpenPartialHomeomorph M LocalPlane)
    (μ : Measure M) (ν : Measure LocalPlane) (ρ : LocalPlane → ℝ≥0)
    (hρ : Measurable ρ) (hPos : ∀ x ∈ e.target, 0 < (ρ x : ℝ))
    (hDensity :
      Measure.map e.toHomeomorphSourceTarget.toMeasurableEquiv (Measure.comap Subtype.val μ) =
        (Measure.comap Subtype.val ν : Measure e.target).withDensity
          (fun x : e.target => (ρ x : ℝ≥0∞)))
    (u : LocalPlane → ℂ) (hSupport : Function.support u ⊆ e.target) :
    (∫ x, ‖extendChartPacket e (inverseHalfDensity ρ u) x‖^2 ∂μ) =
      ∫ x, ‖u x‖^2 ∂ν := by
  rw [integral_sq_norm_extendChartPacket]
  let b := e.toHomeomorphSourceTarget.toMeasurableEquiv
  have he (x : e.source) : (b x : LocalPlane) = e x := rfl
  change (∫ x : e.source, ‖inverseHalfDensity ρ u (b x : LocalPlane)‖^2
      ∂(Measure.comap Subtype.val μ)) = _
  have hρ' : Measurable (fun x : e.target => ρ (x : LocalPlane)) :=
    hρ.comp measurable_subtype_coe
  rw [← (b.measurableEmbedding.integral_map (fun y : e.target =>
    ‖inverseHalfDensity ρ u y‖^2)),hDensity,integral_withDensity_eq_integral_smul hρ']
  have hP (x : e.target) : (ρ x : ℝ≥0) • ‖inverseHalfDensity ρ u x‖^2 = ‖u x‖^2 := by
    change (ρ x : ℝ) * ‖inverseHalfDensity ρ u x‖^2 = ‖u x‖^2
    exact inverseHalfDensity_norm_sq ρ u x (hPos x x.2)
  simp_rw [hP]
  rw [integral_subtype_comap (μ := ν) e.open_target.measurableSet (fun y => ‖u y‖^2),← integral_indicator e.open_target.measurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ e.target
  · simp [hx]
  · have h₀ : u x = 0 := by
      by_contra h
      exact hx (hSupport h)
    simp [hx,h₀]

end PeriodicAcoustic.Remark068
