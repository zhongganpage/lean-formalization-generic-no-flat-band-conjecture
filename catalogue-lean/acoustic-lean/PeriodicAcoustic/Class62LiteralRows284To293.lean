import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow284 :
    checkLocalSharpenedRow sharpenedStoredWitness 284 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 284
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow285 :
    checkLocalSharpenedRow sharpenedStoredWitness 285 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 285
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow286 :
    checkLocalSharpenedRow sharpenedStoredWitness 286 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 286
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow287 :
    checkLocalSharpenedRow sharpenedStoredWitness 287 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 287
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow288 :
    checkLocalSharpenedRow sharpenedStoredWitness 288 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 288
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow289 :
    checkLocalSharpenedRow sharpenedStoredWitness 289 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 289
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow290 :
    checkLocalSharpenedRow sharpenedStoredWitness 290 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 290
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow291 :
    checkLocalSharpenedRow sharpenedStoredWitness 291 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 291
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow292 :
    checkLocalSharpenedRow sharpenedStoredWitness 292 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 292
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow293 :
    checkLocalSharpenedRow sharpenedStoredWitness 293 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 293
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows284To293 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (284 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow284
  · exact sharpenedSourceRow285
  · exact sharpenedSourceRow286
  · exact sharpenedSourceRow287
  · exact sharpenedSourceRow288
  · exact sharpenedSourceRow289
  · exact sharpenedSourceRow290
  · exact sharpenedSourceRow291
  · exact sharpenedSourceRow292
  · exact sharpenedSourceRow293

#print axioms sharpenedSourceRows284To293

end PeriodicAcoustic.Class62
