import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow526 :
    checkLocalSharpenedRow sharpenedStoredWitness 526 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 526
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow527 :
    checkLocalSharpenedRow sharpenedStoredWitness 527 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 527
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow528 :
    checkLocalSharpenedRow sharpenedStoredWitness 528 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 528
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow529 :
    checkLocalSharpenedRow sharpenedStoredWitness 529 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 529
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow530 :
    checkLocalSharpenedRow sharpenedStoredWitness 530 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 530
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow531 :
    checkLocalSharpenedRow sharpenedStoredWitness 531 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 531
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow532 :
    checkLocalSharpenedRow sharpenedStoredWitness 532 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 532
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow533 :
    checkLocalSharpenedRow sharpenedStoredWitness 533 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 533
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow534 :
    checkLocalSharpenedRow sharpenedStoredWitness 534 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 534
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow535 :
    checkLocalSharpenedRow sharpenedStoredWitness 535 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 535
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows526To535 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (526 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow526
  · exact sharpenedSourceRow527
  · exact sharpenedSourceRow528
  · exact sharpenedSourceRow529
  · exact sharpenedSourceRow530
  · exact sharpenedSourceRow531
  · exact sharpenedSourceRow532
  · exact sharpenedSourceRow533
  · exact sharpenedSourceRow534
  · exact sharpenedSourceRow535

#print axioms sharpenedSourceRows526To535

end PeriodicAcoustic.Class62
