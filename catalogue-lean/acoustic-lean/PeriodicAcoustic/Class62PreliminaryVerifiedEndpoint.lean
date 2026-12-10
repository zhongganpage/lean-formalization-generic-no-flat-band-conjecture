import PeriodicAcoustic.Class62PreliminaryProgramLocal
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial0
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial1
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial2
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial3
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial4
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial5
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial6
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial7
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial8
import PeriodicAcoustic.Class62PreliminaryVerifiedAxial9

namespace PeriodicAcoustic.Class62

theorem preliminaryInteriorRows_literal (a : Fin 10) (j : Fin 63) :
    preliminaryLocalRowBound (67 * a.val + j.val + 2) := by
  fin_cases a
  · exact preliminaryVerifiedAxial0 j
  · exact preliminaryVerifiedAxial1 j
  · exact preliminaryVerifiedAxial2 j
  · exact preliminaryVerifiedAxial3 j
  · exact preliminaryVerifiedAxial4 j
  · exact preliminaryVerifiedAxial5 j
  · exact preliminaryVerifiedAxial6 j
  · exact preliminaryVerifiedAxial7 j
  · exact preliminaryVerifiedAxial8 j
  · exact preliminaryVerifiedAxial9 j

theorem checkPreliminaryStoredWitness_literal :
    checkPreliminaryWitness preliminaryRows preliminaryStoredWitness = true := by
  apply checkPreliminaryWitness_of_local
  intro i hi hr
  change i < 670 at hi
  change (((i % 67 : ℕ) : ℤ) - 33).natAbs ≤ 31 at hr
  let a : Fin 10 := ⟨i / 67, by omega⟩
  let j : Fin 63 := ⟨i % 67 - 2, by omega⟩
  have hIndex : 67 * a.val + j.val + 2 = i := by dsimp [a,j]; omega
  rw [← hIndex]
  exact preliminaryInteriorRows_literal a j

#print axioms checkPreliminaryStoredWitness_literal

end PeriodicAcoustic.Class62
