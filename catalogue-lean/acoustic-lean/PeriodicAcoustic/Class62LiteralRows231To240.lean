import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow231 :
    checkLocalSharpenedRow sharpenedStoredWitness 231 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 231
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow232 :
    checkLocalSharpenedRow sharpenedStoredWitness 232 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 232
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow233 :
    checkLocalSharpenedRow sharpenedStoredWitness 233 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 233
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow234 :
    checkLocalSharpenedRow sharpenedStoredWitness 234 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 234
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow235 :
    checkLocalSharpenedRow sharpenedStoredWitness 235 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 235
    (by decide) (by decide) (by decide +kernel)

private def groups236 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 169880, 0, 0, 0, 0, 353137, 176569, 176569, 2930465]

theorem sharpenedSourceRow236 :
    checkLocalSharpenedRow sharpenedStoredWitness 236 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 236
    (by decide) groups236 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups237 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [0, 0, 0, 598055, 299028, 299028, 2536609, 1268305, 1268305, 183520, 91760, 91760, 1701280, 9989846, 1816336, 1816336, 142514, 45880, 0, 0, 0, 19089, 9545, 9545, 5466922]

theorem sharpenedSourceRow237 :
    checkLocalSharpenedRow sharpenedStoredWitness 237 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 237
    (by decide) groups237 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups238 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [897082, 448541, 448541, 565727, 282864, 282864, 2399495, 1199748, 1199748, 1696914, 848457, 848457, 1609319, 9449854, 1718156, 1718156, 135238, 152067, 0, 0, 0, 17131, 8566, 8566, 5179071]

theorem sharpenedSourceRow238 :
    checkLocalSharpenedRow sharpenedStoredWitness 238 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 238
    (by decide) groups238 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups239 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [848591, 424296, 424296, 536716, 268358, 268358, 2276444, 1138222, 1138222, 1604904, 802452, 802452, 1526790, 8965246, 1630045, 1630045, 128670, 143812, 0, 0, 0, 15460, 7730, 7730, 4920034]

theorem sharpenedSourceRow239 :
    checkLocalSharpenedRow sharpenedStoredWitness 239 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 239
    (by decide) groups239 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups240 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [805073, 402537, 402537, 510534, 255267, 255267, 2165398, 1082699, 1082699, 1522358, 761179, 761179, 1452313, 8527917, 1550531, 1550531, 122710, 136407, 0, 0, 0, 14022, 7011, 7011, 4685689]

theorem sharpenedSourceRow240 :
    checkLocalSharpenedRow sharpenedStoredWitness 240 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 240
    (by decide) groups240 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows231To240 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (231 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow231
  · exact sharpenedSourceRow232
  · exact sharpenedSourceRow233
  · exact sharpenedSourceRow234
  · exact sharpenedSourceRow235
  · exact sharpenedSourceRow236
  · exact sharpenedSourceRow237
  · exact sharpenedSourceRow238
  · exact sharpenedSourceRow239
  · exact sharpenedSourceRow240

#print axioms sharpenedSourceRows231To240

end PeriodicAcoustic.Class62
