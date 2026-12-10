import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow148 :
    checkLocalSharpenedRow sharpenedStoredWitness 148 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 148
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow149 :
    checkLocalSharpenedRow sharpenedStoredWitness 149 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 149
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow150 :
    checkLocalSharpenedRow sharpenedStoredWitness 150 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 150
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow151 :
    checkLocalSharpenedRow sharpenedStoredWitness 151 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 151
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow152 :
    checkLocalSharpenedRow sharpenedStoredWitness 152 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 152
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow153 :
    checkLocalSharpenedRow sharpenedStoredWitness 153 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 153
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow154 :
    checkLocalSharpenedRow sharpenedStoredWitness 154 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 154
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow155 :
    checkLocalSharpenedRow sharpenedStoredWitness 155 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 155
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow156 :
    checkLocalSharpenedRow sharpenedStoredWitness 156 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 156
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow157 :
    checkLocalSharpenedRow sharpenedStoredWitness 157 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 157
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows148To157 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (148 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow148
  · exact sharpenedSourceRow149
  · exact sharpenedSourceRow150
  · exact sharpenedSourceRow151
  · exact sharpenedSourceRow152
  · exact sharpenedSourceRow153
  · exact sharpenedSourceRow154
  · exact sharpenedSourceRow155
  · exact sharpenedSourceRow156
  · exact sharpenedSourceRow157

#print axioms sharpenedSourceRows148To157

end PeriodicAcoustic.Class62
