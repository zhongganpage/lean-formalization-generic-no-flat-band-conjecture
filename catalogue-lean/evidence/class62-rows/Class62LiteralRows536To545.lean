import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow536 :
    checkLocalSharpenedRow sharpenedStoredWitness 536 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 536
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow537 :
    checkLocalSharpenedRow sharpenedStoredWitness 537 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 537
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow538 :
    checkLocalSharpenedRow sharpenedStoredWitness 538 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 538
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow539 :
    checkLocalSharpenedRow sharpenedStoredWitness 539 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 539
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow540 :
    checkLocalSharpenedRow sharpenedStoredWitness 540 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 540
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow541 :
    checkLocalSharpenedRow sharpenedStoredWitness 541 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 541
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow542 :
    checkLocalSharpenedRow sharpenedStoredWitness 542 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 542
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow543 :
    checkLocalSharpenedRow sharpenedStoredWitness 543 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 543
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow544 :
    checkLocalSharpenedRow sharpenedStoredWitness 544 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 544
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow545 :
    checkLocalSharpenedRow sharpenedStoredWitness 545 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 545
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows536To545 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (536 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow536
  · exact sharpenedSourceRow537
  · exact sharpenedSourceRow538
  · exact sharpenedSourceRow539
  · exact sharpenedSourceRow540
  · exact sharpenedSourceRow541
  · exact sharpenedSourceRow542
  · exact sharpenedSourceRow543
  · exact sharpenedSourceRow544
  · exact sharpenedSourceRow545

#print axioms sharpenedSourceRows536To545

end PeriodicAcoustic.Class62
