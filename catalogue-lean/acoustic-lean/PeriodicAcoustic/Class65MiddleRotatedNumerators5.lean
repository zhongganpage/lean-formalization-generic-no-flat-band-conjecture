import PeriodicAcoustic.Class65MiddleRotatedNumeratorData

/-! Ordinary-kernel certificate for the 6th rotated output row. -/

namespace PeriodicAcoustic.Class65

open Class63

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell5_0 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) (false,0) =
      archivedRotatedCoefficient (true,1) (false,0) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell5_1 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) (false,1) =
      archivedRotatedCoefficient (true,1) (false,1) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell5_2 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) (false,2) =
      archivedRotatedCoefficient (true,1) (false,2) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell5_3 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) (false,3) =
      archivedRotatedCoefficient (true,1) (false,3) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell5_4 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) (true,0) =
      archivedRotatedCoefficient (true,1) (true,0) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell5_5 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) (true,1) =
      archivedRotatedCoefficient (true,1) (true,1) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell5_6 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) (true,2) =
      archivedRotatedCoefficient (true,1) (true,2) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem verifyRotatedCell5_7 (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) (true,3) =
      archivedRotatedCoefficient (true,1) (true,3) a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem rotatedNumerators5_exact (j : LiftRow) (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) (true,1) j =
      archivedRotatedCoefficient (true,1) j a b := by
  rcases j with ⟨s,k⟩
  cases s <;> fin_cases k
  · exact verifyRotatedCell5_0 a b
  · exact verifyRotatedCell5_1 a b
  · exact verifyRotatedCell5_2 a b
  · exact verifyRotatedCell5_3 a b
  · exact verifyRotatedCell5_4 a b
  · exact verifyRotatedCell5_5 a b
  · exact verifyRotatedCell5_6 a b
  · exact verifyRotatedCell5_7 a b

end PeriodicAcoustic.Class65
