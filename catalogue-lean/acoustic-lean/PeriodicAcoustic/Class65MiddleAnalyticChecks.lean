import PeriodicAcoustic.Class65MiddleAnalyticReplay
import PeriodicAcoustic.Class65MiddleAnalyticKernel

/-! Apply all kernel-verified analytic rows to the physical pencil. -/

namespace PeriodicAcoustic.Class65

/-- Every energy in an archived analytic interval is excluded by the
verified height-seven comparison. -/
theorem not_flat_of_middleWindow_analytic_row (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (ha : r.isAnalytic = true) {e : ℝ} (he : e ∈ r.energies) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  apply not_flat_of_middleAnalyticCheck r he
  have h := List.all_eq_true.mp middleWindowRows_analyticCheck r hr
  simpa only [ha,Bool.not_true,Bool.false_or] using h

end PeriodicAcoustic.Class65
