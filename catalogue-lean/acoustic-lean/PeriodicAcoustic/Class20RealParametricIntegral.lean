import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Order.Compact

/-! Two real parameter derivatives commute with the axial period
average under locally uniform bounds on a compact time interval. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Interval Topology

namespace PeriodicAcoustic.Class20

private theorem continuous_realParameterSlice {U : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ (univ : Set ℝ)))
    {x : ℝ} (hx : x ∈ U) : Continuous (F x) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, mem_univ _⟩)

theorem hasDerivAt_real_parametricUnitIntegral {U : Set ℝ} (hU : IsOpen U)
    {F D : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ (univ : Set ℝ)))
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ (univ : Set ℝ)))
    (hDeriv : ∀ x ∈ U, ∀ t : ℝ, HasDerivAt (fun y => F y t) (D x t) x)
    {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, D x t) x := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let S := closedBall x (δ/2)
  have hS : S ∈ 𝓝 x := closedBall_mem_nhds x (half_pos hδ)
  have hSU : S ⊆ U := (closedBall_subset_ball (half_lt_self hδ)).trans hBall
  have hC : IsCompact (S ×ˢ [[(0 : ℝ),1]]) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  have hDC : ContinuousOn (fun p : ℝ × ℝ => ‖D p.1 p.2‖) (S ×ˢ [[(0 : ℝ),1]]) :=
    (continuous_norm.comp_continuousOn hD).mono (fun _ hp => ⟨hSU hp.1, mem_univ _⟩)
  obtain ⟨M, hM⟩ := hC.bddAbove_image hDC
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := D) (bound := fun _ => M) hS
    ?_ ((continuous_realParameterSlice hF hx).intervalIntegrable 0 1)
    (continuous_realParameterSlice hD hx).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (continuous_realParameterSlice hF hy).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t ht y hy
    have hp : (y,t) ∈ S ×ˢ [[(0 : ℝ),1]] := ⟨hy, uIoc_subset_uIcc ht⟩
    exact hM (mem_image_of_mem (fun p : ℝ × ℝ => ‖D p.1 p.2‖) hp)
  · exact Eventually.of_forall (fun t _ y hy => hDeriv y (hSU hy) t)

/-- Differentiating a period average twice gives the average of the
second derivative along the same parameter direction. -/
theorem hasDerivAt_deriv_real_parametricUnitIntegral {U : Set ℝ} (hU : IsOpen U)
    {F D D' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ (univ : Set ℝ)))
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ (univ : Set ℝ)))
    (hD' : ContinuousOn (Function.uncurry D') (U ×ˢ (univ : Set ℝ)))
    (hDeriv : ∀ x ∈ U, ∀ t : ℝ, HasDerivAt (fun y => F y t) (D x t) x)
    (hDeriv₂ : ∀ x ∈ U, ∀ t : ℝ, HasDerivAt (fun y => D y t) (D' x t) x)
    {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (deriv (fun y => ∫ t in (0 : ℝ)..1, F y t))
      (∫ t in (0 : ℝ)..1, D' x t) x := by
  apply (hasDerivAt_real_parametricUnitIntegral hU hD hD' hDeriv₂ hx).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (hasDerivAt_real_parametricUnitIntegral hU hF hD hDeriv hy).deriv

end PeriodicAcoustic.Class20
