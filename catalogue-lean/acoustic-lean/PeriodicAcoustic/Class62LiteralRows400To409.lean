import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow400 :
    checkLocalSharpenedRow sharpenedStoredWitness 400 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 400
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow401 :
    checkLocalSharpenedRow sharpenedStoredWitness 401 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 401
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow402 :
    checkLocalSharpenedRow sharpenedStoredWitness 402 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 402
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow403 :
    checkLocalSharpenedRow sharpenedStoredWitness 403 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 403
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow404 :
    checkLocalSharpenedRow sharpenedStoredWitness 404 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 404
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow405 :
    checkLocalSharpenedRow sharpenedStoredWitness 405 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 405
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow406 :
    checkLocalSharpenedRow sharpenedStoredWitness 406 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 406
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow407 :
    checkLocalSharpenedRow sharpenedStoredWitness 407 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 407
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow408 :
    checkLocalSharpenedRow sharpenedStoredWitness 408 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 408
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow409 :
    checkLocalSharpenedRow sharpenedStoredWitness 409 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 409
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows400To409 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (400 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow400
  · exact sharpenedSourceRow401
  · exact sharpenedSourceRow402
  · exact sharpenedSourceRow403
  · exact sharpenedSourceRow404
  · exact sharpenedSourceRow405
  · exact sharpenedSourceRow406
  · exact sharpenedSourceRow407
  · exact sharpenedSourceRow408
  · exact sharpenedSourceRow409

#print axioms sharpenedSourceRows400To409

end PeriodicAcoustic.Class62
