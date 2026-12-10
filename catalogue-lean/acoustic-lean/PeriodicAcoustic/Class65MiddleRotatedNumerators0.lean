import PeriodicAcoustic.Class65MiddleRotatedNumeratorData

/-! Ordinary-kernel certificate for the 1th rotated output row. -/

namespace PeriodicAcoustic.Class65

open Class63

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell0_0 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) (false,0) =
      archivedRotatedCoefficient (false,0) (false,0) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell0_1 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) (false,1) =
      archivedRotatedCoefficient (false,0) (false,1) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell0_2 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) (false,2) =
      archivedRotatedCoefficient (false,0) (false,2) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell0_3 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) (false,3) =
      archivedRotatedCoefficient (false,0) (false,3) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell0_4 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) (true,0) =
      archivedRotatedCoefficient (false,0) (true,0) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell0_5 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) (true,1) =
      archivedRotatedCoefficient (false,0) (true,1) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell0_6 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) (true,2) =
      archivedRotatedCoefficient (false,0) (true,2) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell0_7 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) (true,3) =
      archivedRotatedCoefficient (false,0) (true,3) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem rotatedNumerators0_exact (j : LiftRow) (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (false,0) j =
      archivedRotatedCoefficient (false,0) j a b := by
  rcases j with ⟨s,k⟩
  cases s <;> fin_cases k
  · exact verifyRotatedCell0_0 a b
  · exact verifyRotatedCell0_1 a b
  · exact verifyRotatedCell0_2 a b
  · exact verifyRotatedCell0_3 a b
  · exact verifyRotatedCell0_4 a b
  · exact verifyRotatedCell0_5 a b
  · exact verifyRotatedCell0_6 a b
  · exact verifyRotatedCell0_7 a b

end PeriodicAcoustic.Class65
