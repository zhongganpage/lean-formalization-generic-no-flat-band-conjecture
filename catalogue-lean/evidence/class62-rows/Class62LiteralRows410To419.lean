import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow410 :
    checkLocalSharpenedRow sharpenedStoredWitness 410 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 410
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow411 :
    checkLocalSharpenedRow sharpenedStoredWitness 411 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 411
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow412 :
    checkLocalSharpenedRow sharpenedStoredWitness 412 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 412
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow413 :
    checkLocalSharpenedRow sharpenedStoredWitness 413 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 413
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow414 :
    checkLocalSharpenedRow sharpenedStoredWitness 414 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 414
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow415 :
    checkLocalSharpenedRow sharpenedStoredWitness 415 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 415
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow416 :
    checkLocalSharpenedRow sharpenedStoredWitness 416 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 416
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow417 :
    checkLocalSharpenedRow sharpenedStoredWitness 417 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 417
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow418 :
    checkLocalSharpenedRow sharpenedStoredWitness 418 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 418
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow419 :
    checkLocalSharpenedRow sharpenedStoredWitness 419 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 419
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows410To419 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (410 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow410
  · exact sharpenedSourceRow411
  · exact sharpenedSourceRow412
  · exact sharpenedSourceRow413
  · exact sharpenedSourceRow414
  · exact sharpenedSourceRow415
  · exact sharpenedSourceRow416
  · exact sharpenedSourceRow417
  · exact sharpenedSourceRow418
  · exact sharpenedSourceRow419

#print axioms sharpenedSourceRows410To419

end PeriodicAcoustic.Class62
