import PeriodicAcoustic.Class65MiddleAnalyticArithmetic
import PeriodicAcoustic.Class65PointSevenHighEnergy

/-! Apply the archived integer arc test to the verified Class 65
height-seven physical pencil. -/

namespace PeriodicAcoustic.Class65

theorem not_flat_of_middleAnalyticCheck (r : MiddleWindowRow) {e : ℝ}
    (he : e ∈ r.energies) (hCheck : middleAnalyticCheck r.lowerHundredths r.upperHundredths = true) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  obtain ⟨β,_,hβ⟩ := exists_middleAnalyticPhase_of_check r he hCheck
  exact DetuningRegime.not_flat_seven_of_horizontalSquaresAvoid hβ

end PeriodicAcoustic.Class65
