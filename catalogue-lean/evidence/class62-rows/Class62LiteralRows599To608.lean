import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow599 :
    checkLocalSharpenedRow sharpenedStoredWitness 599 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 599
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow600 :
    checkLocalSharpenedRow sharpenedStoredWitness 600 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 600
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow601 :
    checkLocalSharpenedRow sharpenedStoredWitness 601 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 601
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow602 :
    checkLocalSharpenedRow sharpenedStoredWitness 602 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 602
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow603 :
    checkLocalSharpenedRow sharpenedStoredWitness 603 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 603
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow604 :
    checkLocalSharpenedRow sharpenedStoredWitness 604 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 604
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow605 :
    checkLocalSharpenedRow sharpenedStoredWitness 605 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 605
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow606 :
    checkLocalSharpenedRow sharpenedStoredWitness 606 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 606
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow607 :
    checkLocalSharpenedRow sharpenedStoredWitness 607 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 607
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow608 :
    checkLocalSharpenedRow sharpenedStoredWitness 608 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 608
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows599To608 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (599 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow599
  · exact sharpenedSourceRow600
  · exact sharpenedSourceRow601
  · exact sharpenedSourceRow602
  · exact sharpenedSourceRow603
  · exact sharpenedSourceRow604
  · exact sharpenedSourceRow605
  · exact sharpenedSourceRow606
  · exact sharpenedSourceRow607
  · exact sharpenedSourceRow608

#print axioms sharpenedSourceRows599To608

end PeriodicAcoustic.Class62
