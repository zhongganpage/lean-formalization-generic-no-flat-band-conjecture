import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow337 :
    checkLocalSharpenedRow sharpenedStoredWitness 337 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 337
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow338 :
    checkLocalSharpenedRow sharpenedStoredWitness 338 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 338
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow339 :
    checkLocalSharpenedRow sharpenedStoredWitness 339 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 339
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow340 :
    checkLocalSharpenedRow sharpenedStoredWitness 340 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 340
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow341 :
    checkLocalSharpenedRow sharpenedStoredWitness 341 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 341
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow342 :
    checkLocalSharpenedRow sharpenedStoredWitness 342 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 342
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow343 :
    checkLocalSharpenedRow sharpenedStoredWitness 343 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 343
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow344 :
    checkLocalSharpenedRow sharpenedStoredWitness 344 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 344
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow345 :
    checkLocalSharpenedRow sharpenedStoredWitness 345 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 345
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows337To345 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (337 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow337
  · exact sharpenedSourceRow338
  · exact sharpenedSourceRow339
  · exact sharpenedSourceRow340
  · exact sharpenedSourceRow341
  · exact sharpenedSourceRow342
  · exact sharpenedSourceRow343
  · exact sharpenedSourceRow344
  · exact sharpenedSourceRow345

#print axioms sharpenedSourceRows337To345

end PeriodicAcoustic.Class62
