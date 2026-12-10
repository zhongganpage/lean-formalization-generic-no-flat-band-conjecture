import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow158 :
    checkLocalSharpenedRow sharpenedStoredWitness 158 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 158
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow159 :
    checkLocalSharpenedRow sharpenedStoredWitness 159 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 159
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow160 :
    checkLocalSharpenedRow sharpenedStoredWitness 160 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 160
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow161 :
    checkLocalSharpenedRow sharpenedStoredWitness 161 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 161
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow162 :
    checkLocalSharpenedRow sharpenedStoredWitness 162 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 162
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow163 :
    checkLocalSharpenedRow sharpenedStoredWitness 163 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 163
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow164 :
    checkLocalSharpenedRow sharpenedStoredWitness 164 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 164
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow165 :
    checkLocalSharpenedRow sharpenedStoredWitness 165 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 165
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow166 :
    checkLocalSharpenedRow sharpenedStoredWitness 166 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 166
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow167 :
    checkLocalSharpenedRow sharpenedStoredWitness 167 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 167
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows158To167 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (158 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow158
  · exact sharpenedSourceRow159
  · exact sharpenedSourceRow160
  · exact sharpenedSourceRow161
  · exact sharpenedSourceRow162
  · exact sharpenedSourceRow163
  · exact sharpenedSourceRow164
  · exact sharpenedSourceRow165
  · exact sharpenedSourceRow166
  · exact sharpenedSourceRow167

#print axioms sharpenedSourceRows158To167

end PeriodicAcoustic.Class62
