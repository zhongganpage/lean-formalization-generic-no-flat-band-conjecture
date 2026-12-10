import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow473 :
    checkLocalSharpenedRow sharpenedStoredWitness 473 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 473
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow474 :
    checkLocalSharpenedRow sharpenedStoredWitness 474 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 474
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow475 :
    checkLocalSharpenedRow sharpenedStoredWitness 475 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 475
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow476 :
    checkLocalSharpenedRow sharpenedStoredWitness 476 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 476
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow477 :
    checkLocalSharpenedRow sharpenedStoredWitness 477 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 477
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow478 :
    checkLocalSharpenedRow sharpenedStoredWitness 478 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 478
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow479 :
    checkLocalSharpenedRow sharpenedStoredWitness 479 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 479
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow480 :
    checkLocalSharpenedRow sharpenedStoredWitness 480 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 480
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow481 :
    checkLocalSharpenedRow sharpenedStoredWitness 481 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 481
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow482 :
    checkLocalSharpenedRow sharpenedStoredWitness 482 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 482
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows473To482 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (473 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow473
  · exact sharpenedSourceRow474
  · exact sharpenedSourceRow475
  · exact sharpenedSourceRow476
  · exact sharpenedSourceRow477
  · exact sharpenedSourceRow478
  · exact sharpenedSourceRow479
  · exact sharpenedSourceRow480
  · exact sharpenedSourceRow481
  · exact sharpenedSourceRow482

#print axioms sharpenedSourceRows473To482

end PeriodicAcoustic.Class62
