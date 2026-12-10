import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow294 :
    checkLocalSharpenedRow sharpenedStoredWitness 294 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 294
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow295 :
    checkLocalSharpenedRow sharpenedStoredWitness 295 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 295
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow296 :
    checkLocalSharpenedRow sharpenedStoredWitness 296 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 296
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows294To296 (j : Fin 3) :
    checkLocalSharpenedRow sharpenedStoredWitness (294 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow294
  · exact sharpenedSourceRow295
  · exact sharpenedSourceRow296

#print axioms sharpenedSourceRows294To296

end PeriodicAcoustic.Class62
