import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow22 :
    checkLocalSharpenedRow sharpenedStoredWitness 22 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 22
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow23 :
    checkLocalSharpenedRow sharpenedStoredWitness 23 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 23
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow24 :
    checkLocalSharpenedRow sharpenedStoredWitness 24 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 24
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow25 :
    checkLocalSharpenedRow sharpenedStoredWitness 25 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 25
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow26 :
    checkLocalSharpenedRow sharpenedStoredWitness 26 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 26
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow27 :
    checkLocalSharpenedRow sharpenedStoredWitness 27 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 27
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow28 :
    checkLocalSharpenedRow sharpenedStoredWitness 28 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 28
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow29 :
    checkLocalSharpenedRow sharpenedStoredWitness 29 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 29
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow30 :
    checkLocalSharpenedRow sharpenedStoredWitness 30 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 30
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow31 :
    checkLocalSharpenedRow sharpenedStoredWitness 31 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 31
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows22To31 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (22 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow22
  · exact sharpenedSourceRow23
  · exact sharpenedSourceRow24
  · exact sharpenedSourceRow25
  · exact sharpenedSourceRow26
  · exact sharpenedSourceRow27
  · exact sharpenedSourceRow28
  · exact sharpenedSourceRow29
  · exact sharpenedSourceRow30
  · exact sharpenedSourceRow31

#print axioms sharpenedSourceRows22To31

end PeriodicAcoustic.Class62
