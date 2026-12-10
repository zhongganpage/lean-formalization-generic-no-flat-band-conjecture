import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow274 :
    checkLocalSharpenedRow sharpenedStoredWitness 274 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 274
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow275 :
    checkLocalSharpenedRow sharpenedStoredWitness 275 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 275
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow276 :
    checkLocalSharpenedRow sharpenedStoredWitness 276 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 276
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow277 :
    checkLocalSharpenedRow sharpenedStoredWitness 277 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 277
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow278 :
    checkLocalSharpenedRow sharpenedStoredWitness 278 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 278
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow279 :
    checkLocalSharpenedRow sharpenedStoredWitness 279 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 279
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow280 :
    checkLocalSharpenedRow sharpenedStoredWitness 280 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 280
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow281 :
    checkLocalSharpenedRow sharpenedStoredWitness 281 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 281
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow282 :
    checkLocalSharpenedRow sharpenedStoredWitness 282 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 282
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow283 :
    checkLocalSharpenedRow sharpenedStoredWitness 283 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 283
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows274To283 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (274 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow274
  · exact sharpenedSourceRow275
  · exact sharpenedSourceRow276
  · exact sharpenedSourceRow277
  · exact sharpenedSourceRow278
  · exact sharpenedSourceRow279
  · exact sharpenedSourceRow280
  · exact sharpenedSourceRow281
  · exact sharpenedSourceRow282
  · exact sharpenedSourceRow283

#print axioms sharpenedSourceRows274To283

end PeriodicAcoustic.Class62
