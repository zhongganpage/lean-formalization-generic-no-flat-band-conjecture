import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow221 :
    checkLocalSharpenedRow sharpenedStoredWitness 221 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 221
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow222 :
    checkLocalSharpenedRow sharpenedStoredWitness 222 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 222
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow223 :
    checkLocalSharpenedRow sharpenedStoredWitness 223 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 223
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow224 :
    checkLocalSharpenedRow sharpenedStoredWitness 224 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 224
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow225 :
    checkLocalSharpenedRow sharpenedStoredWitness 225 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 225
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow226 :
    checkLocalSharpenedRow sharpenedStoredWitness 226 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 226
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow227 :
    checkLocalSharpenedRow sharpenedStoredWitness 227 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 227
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow228 :
    checkLocalSharpenedRow sharpenedStoredWitness 228 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 228
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow229 :
    checkLocalSharpenedRow sharpenedStoredWitness 229 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 229
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow230 :
    checkLocalSharpenedRow sharpenedStoredWitness 230 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 230
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows221To230 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (221 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow221
  · exact sharpenedSourceRow222
  · exact sharpenedSourceRow223
  · exact sharpenedSourceRow224
  · exact sharpenedSourceRow225
  · exact sharpenedSourceRow226
  · exact sharpenedSourceRow227
  · exact sharpenedSourceRow228
  · exact sharpenedSourceRow229
  · exact sharpenedSourceRow230

#print axioms sharpenedSourceRows221To230

end PeriodicAcoustic.Class62
