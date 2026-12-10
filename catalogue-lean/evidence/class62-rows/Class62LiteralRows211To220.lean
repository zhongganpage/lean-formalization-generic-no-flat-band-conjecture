import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow211 :
    checkLocalSharpenedRow sharpenedStoredWitness 211 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 211
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow212 :
    checkLocalSharpenedRow sharpenedStoredWitness 212 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 212
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow213 :
    checkLocalSharpenedRow sharpenedStoredWitness 213 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 213
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow214 :
    checkLocalSharpenedRow sharpenedStoredWitness 214 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 214
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow215 :
    checkLocalSharpenedRow sharpenedStoredWitness 215 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 215
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow216 :
    checkLocalSharpenedRow sharpenedStoredWitness 216 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 216
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow217 :
    checkLocalSharpenedRow sharpenedStoredWitness 217 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 217
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow218 :
    checkLocalSharpenedRow sharpenedStoredWitness 218 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 218
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow219 :
    checkLocalSharpenedRow sharpenedStoredWitness 219 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 219
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow220 :
    checkLocalSharpenedRow sharpenedStoredWitness 220 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 220
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows211To220 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (211 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow211
  · exact sharpenedSourceRow212
  · exact sharpenedSourceRow213
  · exact sharpenedSourceRow214
  · exact sharpenedSourceRow215
  · exact sharpenedSourceRow216
  · exact sharpenedSourceRow217
  · exact sharpenedSourceRow218
  · exact sharpenedSourceRow219
  · exact sharpenedSourceRow220

#print axioms sharpenedSourceRows211To220

end PeriodicAcoustic.Class62
