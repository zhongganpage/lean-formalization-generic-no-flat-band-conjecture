import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow589 :
    checkLocalSharpenedRow sharpenedStoredWitness 589 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 589
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow590 :
    checkLocalSharpenedRow sharpenedStoredWitness 590 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 590
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow591 :
    checkLocalSharpenedRow sharpenedStoredWitness 591 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 591
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow592 :
    checkLocalSharpenedRow sharpenedStoredWitness 592 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 592
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow593 :
    checkLocalSharpenedRow sharpenedStoredWitness 593 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 593
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow594 :
    checkLocalSharpenedRow sharpenedStoredWitness 594 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 594
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow595 :
    checkLocalSharpenedRow sharpenedStoredWitness 595 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 595
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow596 :
    checkLocalSharpenedRow sharpenedStoredWitness 596 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 596
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow597 :
    checkLocalSharpenedRow sharpenedStoredWitness 597 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 597
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow598 :
    checkLocalSharpenedRow sharpenedStoredWitness 598 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 598
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows589To598 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (589 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow589
  · exact sharpenedSourceRow590
  · exact sharpenedSourceRow591
  · exact sharpenedSourceRow592
  · exact sharpenedSourceRow593
  · exact sharpenedSourceRow594
  · exact sharpenedSourceRow595
  · exact sharpenedSourceRow596
  · exact sharpenedSourceRow597
  · exact sharpenedSourceRow598

#print axioms sharpenedSourceRows589To598

end PeriodicAcoustic.Class62
