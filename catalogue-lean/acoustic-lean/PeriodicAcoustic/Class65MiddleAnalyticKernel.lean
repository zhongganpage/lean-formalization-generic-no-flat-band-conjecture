import PeriodicAcoustic.Class65MiddleAnalyticArithmetic
import PeriodicAcoustic.Class65MiddleWindowData

/-! Kernel replay of the archived arc arithmetic in its original source
blocks. Each proof reduces only the rows in one finite block. -/

namespace PeriodicAcoustic.Class65

/-- Every archived analytic row passes its integer square-root test. -/
theorem middleWindowRows_analyticCheck :
    middleWindowRows.all
      (fun r => !r.isAnalytic || middleAnalyticCheck r.lowerHundredths r.upperHundredths) = true := by
  simp only [middleWindowRows,List.all_append,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

end PeriodicAcoustic.Class65
