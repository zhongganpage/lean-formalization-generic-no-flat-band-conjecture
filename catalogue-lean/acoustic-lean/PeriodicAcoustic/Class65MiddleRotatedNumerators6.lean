import PeriodicAcoustic.Class65MiddleRotatedNumeratorData

/-! Ordinary-kernel certificate for the 7th rotated output row. -/

namespace PeriodicAcoustic.Class65

open Class63

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell6_0 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) (false,0) =
      archivedRotatedCoefficient (true,2) (false,0) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell6_1 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) (false,1) =
      archivedRotatedCoefficient (true,2) (false,1) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell6_2 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) (false,2) =
      archivedRotatedCoefficient (true,2) (false,2) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell6_3 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) (false,3) =
      archivedRotatedCoefficient (true,2) (false,3) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell6_4 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) (true,0) =
      archivedRotatedCoefficient (true,2) (true,0) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell6_5 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) (true,1) =
      archivedRotatedCoefficient (true,2) (true,1) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell6_6 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) (true,2) =
      archivedRotatedCoefficient (true,2) (true,2) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell6_7 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) (true,3) =
      archivedRotatedCoefficient (true,2) (true,3) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem rotatedNumerators6_exact (j : LiftRow) (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,2) j =
      archivedRotatedCoefficient (true,2) j a b := by
  rcases j with ⟨s,k⟩
  cases s <;> fin_cases k
  · exact verifyRotatedCell6_0 a b
  · exact verifyRotatedCell6_1 a b
  · exact verifyRotatedCell6_2 a b
  · exact verifyRotatedCell6_3 a b
  · exact verifyRotatedCell6_4 a b
  · exact verifyRotatedCell6_5 a b
  · exact verifyRotatedCell6_6 a b
  · exact verifyRotatedCell6_7 a b

end PeriodicAcoustic.Class65
