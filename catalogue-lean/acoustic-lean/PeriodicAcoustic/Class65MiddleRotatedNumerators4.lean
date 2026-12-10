import PeriodicAcoustic.Class65MiddleRotatedNumeratorData

/-! Ordinary-kernel certificate for the 5th rotated output row. -/

namespace PeriodicAcoustic.Class65

open Class63

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell4_0 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) (false,0) =
      archivedRotatedCoefficient (true,0) (false,0) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell4_1 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) (false,1) =
      archivedRotatedCoefficient (true,0) (false,1) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell4_2 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) (false,2) =
      archivedRotatedCoefficient (true,0) (false,2) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell4_3 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) (false,3) =
      archivedRotatedCoefficient (true,0) (false,3) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell4_4 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) (true,0) =
      archivedRotatedCoefficient (true,0) (true,0) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell4_5 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) (true,1) =
      archivedRotatedCoefficient (true,0) (true,1) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell4_6 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) (true,2) =
      archivedRotatedCoefficient (true,0) (true,2) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell4_7 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) (true,3) =
      archivedRotatedCoefficient (true,0) (true,3) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem rotatedNumerators4_exact (j : LiftRow) (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,0) j =
      archivedRotatedCoefficient (true,0) j a b := by
  rcases j with ⟨s,k⟩
  cases s <;> fin_cases k
  · exact verifyRotatedCell4_0 a b
  · exact verifyRotatedCell4_1 a b
  · exact verifyRotatedCell4_2 a b
  · exact verifyRotatedCell4_3 a b
  · exact verifyRotatedCell4_4 a b
  · exact verifyRotatedCell4_5 a b
  · exact verifyRotatedCell4_6 a b
  · exact verifyRotatedCell4_7 a b

end PeriodicAcoustic.Class65
