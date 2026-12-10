import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow32 :
    checkLocalSharpenedRow sharpenedStoredWitness 32 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 32
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow33 :
    checkLocalSharpenedRow sharpenedStoredWitness 33 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 33
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow34 :
    checkLocalSharpenedRow sharpenedStoredWitness 34 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 34
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow35 :
    checkLocalSharpenedRow sharpenedStoredWitness 35 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 35
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow36 :
    checkLocalSharpenedRow sharpenedStoredWitness 36 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 36
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow37 :
    checkLocalSharpenedRow sharpenedStoredWitness 37 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 37
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow38 :
    checkLocalSharpenedRow sharpenedStoredWitness 38 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 38
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow39 :
    checkLocalSharpenedRow sharpenedStoredWitness 39 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 39
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow40 :
    checkLocalSharpenedRow sharpenedStoredWitness 40 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 40
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow41 :
    checkLocalSharpenedRow sharpenedStoredWitness 41 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 41
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows32To41 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (32 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow32
  · exact sharpenedSourceRow33
  · exact sharpenedSourceRow34
  · exact sharpenedSourceRow35
  · exact sharpenedSourceRow36
  · exact sharpenedSourceRow37
  · exact sharpenedSourceRow38
  · exact sharpenedSourceRow39
  · exact sharpenedSourceRow40
  · exact sharpenedSourceRow41

#print axioms sharpenedSourceRows32To41

end PeriodicAcoustic.Class62
