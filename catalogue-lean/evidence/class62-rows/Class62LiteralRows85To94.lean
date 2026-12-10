import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow85 :
    checkLocalSharpenedRow sharpenedStoredWitness 85 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 85
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow86 :
    checkLocalSharpenedRow sharpenedStoredWitness 86 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 86
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow87 :
    checkLocalSharpenedRow sharpenedStoredWitness 87 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 87
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow88 :
    checkLocalSharpenedRow sharpenedStoredWitness 88 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 88
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow89 :
    checkLocalSharpenedRow sharpenedStoredWitness 89 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 89
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow90 :
    checkLocalSharpenedRow sharpenedStoredWitness 90 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 90
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow91 :
    checkLocalSharpenedRow sharpenedStoredWitness 91 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 91
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow92 :
    checkLocalSharpenedRow sharpenedStoredWitness 92 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 92
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow93 :
    checkLocalSharpenedRow sharpenedStoredWitness 93 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 93
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow94 :
    checkLocalSharpenedRow sharpenedStoredWitness 94 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 94
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows85To94 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (85 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow85
  · exact sharpenedSourceRow86
  · exact sharpenedSourceRow87
  · exact sharpenedSourceRow88
  · exact sharpenedSourceRow89
  · exact sharpenedSourceRow90
  · exact sharpenedSourceRow91
  · exact sharpenedSourceRow92
  · exact sharpenedSourceRow93
  · exact sharpenedSourceRow94

#print axioms sharpenedSourceRows85To94

end PeriodicAcoustic.Class62
