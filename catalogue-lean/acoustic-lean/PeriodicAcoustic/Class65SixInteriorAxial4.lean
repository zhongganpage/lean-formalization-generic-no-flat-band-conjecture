import PeriodicAcoustic.Class65InteriorFastRowDecider

/-! Literal kernel checks, restricted to one axial index of the Class 65 interior. -/

namespace PeriodicAcoustic.Class65.DetuningRegime

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem block0 : pointSix.interiorFastBlockDecision 4 0 = true := by
  decide +kernel

private theorem block1 : pointSix.interiorFastBlockDecision 4 1 = true := by
  decide +kernel

private theorem block2 : pointSix.interiorFastBlockDecision 4 2 = true := by
  decide +kernel

private theorem block3 : pointSix.interiorFastBlockDecision 4 3 = true := by
  decide +kernel

private theorem block4 : pointSix.interiorFastBlockDecision 4 4 = true := by
  decide +kernel

private theorem block5 : pointSix.interiorFastBlockDecision 4 5 = true := by
  decide +kernel

private theorem block6 : pointSix.interiorFastBlockDecision 4 6 = true := by
  decide +kernel

private theorem block7 : pointSix.interiorFastBlockDecision 4 7 = true := by
  decide +kernel

private theorem block8 : pointSix.interiorFastBlockDecision 4 8 = true := by
  decide +kernel

private theorem block9 : pointSix.interiorFastBlockDecision 4 9 = true := by
  decide +kernel

theorem sixInteriorAxial4 (b : Fin 10) : pointSix.interiorBlockDecision 4 b = true := by
  rw [← pointSix.interiorFastBlockDecision_eq]
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9

end PeriodicAcoustic.Class65.DetuningRegime
