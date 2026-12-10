import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow95 :
    checkLocalSharpenedRow sharpenedStoredWitness 95 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 95
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow96 :
    checkLocalSharpenedRow sharpenedStoredWitness 96 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 96
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow97 :
    checkLocalSharpenedRow sharpenedStoredWitness 97 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 97
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow98 :
    checkLocalSharpenedRow sharpenedStoredWitness 98 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 98
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow99 :
    checkLocalSharpenedRow sharpenedStoredWitness 99 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 99
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow100 :
    checkLocalSharpenedRow sharpenedStoredWitness 100 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 100
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow101 :
    checkLocalSharpenedRow sharpenedStoredWitness 101 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 101
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow102 :
    checkLocalSharpenedRow sharpenedStoredWitness 102 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 102
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow103 :
    checkLocalSharpenedRow sharpenedStoredWitness 103 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 103
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow104 :
    checkLocalSharpenedRow sharpenedStoredWitness 104 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 104
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows95To104 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (95 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow95
  · exact sharpenedSourceRow96
  · exact sharpenedSourceRow97
  · exact sharpenedSourceRow98
  · exact sharpenedSourceRow99
  · exact sharpenedSourceRow100
  · exact sharpenedSourceRow101
  · exact sharpenedSourceRow102
  · exact sharpenedSourceRow103
  · exact sharpenedSourceRow104

#print axioms sharpenedSourceRows95To104

end PeriodicAcoustic.Class62
