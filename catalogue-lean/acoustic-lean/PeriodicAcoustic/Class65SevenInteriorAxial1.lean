import PeriodicAcoustic.Class65InteriorFastRowDecider

/-! Literal kernel checks, restricted to one axial index of the Class 65 interior. -/

namespace PeriodicAcoustic.Class65.DetuningRegime

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem block0 : pointSeven.interiorFastBlockDecision 1 0 = true := by
  decide +kernel

private theorem block1 : pointSeven.interiorFastBlockDecision 1 1 = true := by
  decide +kernel

private theorem block2 : pointSeven.interiorFastBlockDecision 1 2 = true := by
  decide +kernel

private theorem block3 : pointSeven.interiorFastBlockDecision 1 3 = true := by
  decide +kernel

private theorem block4 : pointSeven.interiorFastBlockDecision 1 4 = true := by
  decide +kernel

private theorem block5 : pointSeven.interiorFastBlockDecision 1 5 = true := by
  decide +kernel

private theorem block6 : pointSeven.interiorFastBlockDecision 1 6 = true := by
  decide +kernel

private theorem block7 : pointSeven.interiorFastBlockDecision 1 7 = true := by
  decide +kernel

private theorem block8 : pointSeven.interiorFastBlockDecision 1 8 = true := by
  decide +kernel

private theorem block9 : pointSeven.interiorFastBlockDecision 1 9 = true := by
  decide +kernel

theorem sevenInteriorAxial1 (b : Fin 10) : pointSeven.interiorBlockDecision 1 b = true := by
  rw [← pointSeven.interiorFastBlockDecision_eq]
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
