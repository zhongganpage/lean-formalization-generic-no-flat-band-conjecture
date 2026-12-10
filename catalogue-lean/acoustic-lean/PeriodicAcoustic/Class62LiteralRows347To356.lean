import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow347 :
    checkLocalSharpenedRow sharpenedStoredWitness 347 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 347
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow348 :
    checkLocalSharpenedRow sharpenedStoredWitness 348 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 348
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow349 :
    checkLocalSharpenedRow sharpenedStoredWitness 349 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 349
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow350 :
    checkLocalSharpenedRow sharpenedStoredWitness 350 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 350
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow351 :
    checkLocalSharpenedRow sharpenedStoredWitness 351 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 351
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow352 :
    checkLocalSharpenedRow sharpenedStoredWitness 352 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 352
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow353 :
    checkLocalSharpenedRow sharpenedStoredWitness 353 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 353
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow354 :
    checkLocalSharpenedRow sharpenedStoredWitness 354 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 354
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow355 :
    checkLocalSharpenedRow sharpenedStoredWitness 355 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 355
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow356 :
    checkLocalSharpenedRow sharpenedStoredWitness 356 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 356
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows347To356 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (347 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow347
  · exact sharpenedSourceRow348
  · exact sharpenedSourceRow349
  · exact sharpenedSourceRow350
  · exact sharpenedSourceRow351
  · exact sharpenedSourceRow352
  · exact sharpenedSourceRow353
  · exact sharpenedSourceRow354
  · exact sharpenedSourceRow355
  · exact sharpenedSourceRow356

#print axioms sharpenedSourceRows347To356

end PeriodicAcoustic.Class62
