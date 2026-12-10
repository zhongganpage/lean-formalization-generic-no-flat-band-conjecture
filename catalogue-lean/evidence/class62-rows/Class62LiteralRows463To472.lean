import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow463 :
    checkLocalSharpenedRow sharpenedStoredWitness 463 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 463
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow464 :
    checkLocalSharpenedRow sharpenedStoredWitness 464 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 464
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow465 :
    checkLocalSharpenedRow sharpenedStoredWitness 465 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 465
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow466 :
    checkLocalSharpenedRow sharpenedStoredWitness 466 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 466
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow467 :
    checkLocalSharpenedRow sharpenedStoredWitness 467 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 467
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow468 :
    checkLocalSharpenedRow sharpenedStoredWitness 468 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 468
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow469 :
    checkLocalSharpenedRow sharpenedStoredWitness 469 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 469
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow470 :
    checkLocalSharpenedRow sharpenedStoredWitness 470 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 470
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow471 :
    checkLocalSharpenedRow sharpenedStoredWitness 471 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 471
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow472 :
    checkLocalSharpenedRow sharpenedStoredWitness 472 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 472
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows463To472 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (463 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow463
  · exact sharpenedSourceRow464
  · exact sharpenedSourceRow465
  · exact sharpenedSourceRow466
  · exact sharpenedSourceRow467
  · exact sharpenedSourceRow468
  · exact sharpenedSourceRow469
  · exact sharpenedSourceRow470
  · exact sharpenedSourceRow471
  · exact sharpenedSourceRow472

#print axioms sharpenedSourceRows463To472

end PeriodicAcoustic.Class62
