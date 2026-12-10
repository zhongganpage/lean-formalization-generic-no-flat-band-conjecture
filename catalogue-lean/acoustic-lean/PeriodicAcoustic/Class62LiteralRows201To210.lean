import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups201 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [805073, 402537, 402537, 565727, 282864, 282864, 2399495, 1199748, 1199748, 1512422, 756211, 756211, 1609319, 9449854, 1718156, 1718156, 152067, 135238, 0, 0, 0, 19089, 9545, 9545, 5478669]

theorem sharpenedSourceRow201 :
    checkLocalSharpenedRow sharpenedStoredWitness 201 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 201
    (by decide) groups201 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups202 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [848591, 424296, 424296, 598055, 299028, 299028, 2536609, 1268305, 1268305, 1593862, 796931, 796931, 1701280, 9989846, 1816336, 1816336, 45880, 142514, 0, 0, 0, 353137, 176569, 176569, 2713899]

theorem sharpenedSourceRow202 :
    checkLocalSharpenedRow sharpenedStoredWitness 202 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 202
    (by decide) groups202 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups203 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [897082, 448541, 448541, 0, 0, 0, 0, 0, 0, 1804906, 902453, 902453, 0, 0, 0, 0, 0, 169880, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow203 :
    checkLocalSharpenedRow sharpenedStoredWitness 203 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 203
    (by decide) groups203 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups204 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow204 :
    checkLocalSharpenedRow sharpenedStoredWitness 204 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 204
    (by decide) groups204 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow205 :
    checkLocalSharpenedRow sharpenedStoredWitness 205 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 205
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow206 :
    checkLocalSharpenedRow sharpenedStoredWitness 206 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 206
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow207 :
    checkLocalSharpenedRow sharpenedStoredWitness 207 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 207
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow208 :
    checkLocalSharpenedRow sharpenedStoredWitness 208 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 208
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow209 :
    checkLocalSharpenedRow sharpenedStoredWitness 209 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 209
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow210 :
    checkLocalSharpenedRow sharpenedStoredWitness 210 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 210
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows201To210 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (201 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow201
  · exact sharpenedSourceRow202
  · exact sharpenedSourceRow203
  · exact sharpenedSourceRow204
  · exact sharpenedSourceRow205
  · exact sharpenedSourceRow206
  · exact sharpenedSourceRow207
  · exact sharpenedSourceRow208
  · exact sharpenedSourceRow209
  · exact sharpenedSourceRow210

#print axioms sharpenedSourceRows201To210

end PeriodicAcoustic.Class62
