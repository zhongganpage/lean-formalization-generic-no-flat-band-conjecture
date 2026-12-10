import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Order.Compact

/-! A compact-interval differentiation rule for jointly continuous
parameter integrands and their derivatives. -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology Interval

namespace PeriodicAcoustic.Class20

private theorem continuous_intervalSlice
    {H Z : Type*} [TopologicalSpace H] [TopologicalSpace Z] {U : Set H}
    {G : H → ℝ → Z}
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ (univ : Set ℝ)))
    {y : H} (hy : y ∈ U) : Continuous (G y) := by
  rw [← continuousOn_univ]
  exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hy, mem_univ _⟩)

theorem hasFDerivAt_parametricIntervalIntegral
    {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [ProperSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set H} (hU : IsOpen U) {F : H → ℝ → E} {D : H → ℝ → H →L[ℂ] E}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ (univ : Set ℝ)))
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ (univ : Set ℝ)))
    (hDeriv : ∀ x ∈ U, ∀ s : ℝ, HasFDerivAt (fun y => F y s) (D x s) x)
    {x : H} (hx : x ∈ U) (a b : ℝ) :
    HasFDerivAt (fun y => ∫ s in a..b, F y s) (∫ s in a..b, D x s) x := by
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let S := closedBall x (δ/2)
  have hS : S ∈ 𝓝 x := closedBall_mem_nhds x (half_pos hδ)
  have hSU : S ⊆ U := (closedBall_subset_ball (half_lt_self hδ)).trans hB
  have hC : IsCompact (S ×ˢ [[a,b]]) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  have hDC : ContinuousOn (fun p : H × ℝ => ‖D p.1 p.2‖) (S ×ˢ [[a,b]]) :=
    (continuous_norm.comp_continuousOn hD).mono (fun _ hp => ⟨hSU hp.1, mem_univ _⟩)
  obtain ⟨M, hM⟩ := hC.bddAbove_image hDC
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (F := F) (F' := D) (bound := fun _ => M) hS
    ?_ ((continuous_intervalSlice hF hx).intervalIntegrable a b)
    (continuous_intervalSlice hD hx).aestronglyMeasurable
    ?_ (continuous_const.intervalIntegrable a b) ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (continuous_intervalSlice hF hy).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s hs y hy
    have hp : (y,s) ∈ S ×ˢ [[a,b]] := ⟨hy, uIoc_subset_uIcc hs⟩
    exact hM (mem_image_of_mem (fun p : H × ℝ => ‖D p.1 p.2‖) hp)
  · exact Eventually.of_forall (fun s _ y hy => hDeriv y (hSU hy) s)

end PeriodicAcoustic.Class20
