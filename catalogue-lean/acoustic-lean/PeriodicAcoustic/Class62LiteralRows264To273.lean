import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups264 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [45549232, 8281679, 8281679, 693190, 687394, 5239124, 2276444, 2619562, 1138222, 2619562, 1138222, 3492750, 1512422, 1746375, 756211, 1746375, 756211, 21836506, 1198005, 0, 0, 0, 17131, 8566, 8566, 9449854, 1718156, 1718156, 142514, 143812, 1830388, 915194, 915194, 1233395, 616698, 616698, 6791631]

theorem sharpenedSourceRow264 :
    checkLocalSharpenedRow sharpenedStoredWitness 264 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 264
    (by decide) groups264 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups265 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [48011353, 8729337, 8729337, 730844, 724402, 5522320, 2399495, 2761160, 1199748, 2761160, 1199748, 3681547, 1593862, 1840774, 796931, 1840774, 796931, 23016857, 1257791, 0, 0, 0, 19089, 9545, 9545, 9989846, 1816336, 1816336, 169880, 152067, 1934981, 967491, 967491, 1065754, 532877, 532877, 7179725]

theorem sharpenedSourceRow265 :
    checkLocalSharpenedRow sharpenedStoredWitness 265 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 265
    (by decide) groups265 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups266 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [50754859, 9228157, 9228157, 707700, 765623, 5837881, 2536609, 2918941, 1268305, 2918941, 1268305, 3891921, 1804906, 1945961, 902453, 1945961, 902453, 24332106, 3128160, 0, 0, 0, 353137, 176569, 176569, 0, 0, 0, 0, 45880, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow266 :
    checkLocalSharpenedRow sharpenedStoredWitness 266 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 266
    (by decide) groups266 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups267 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [0, 0, 0, 0, 77700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow267 :
    checkLocalSharpenedRow sharpenedStoredWitness 267 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 267
    (by decide) groups267 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow268 :
    checkLocalSharpenedRow sharpenedStoredWitness 268 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 268
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow269 :
    checkLocalSharpenedRow sharpenedStoredWitness 269 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 269
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow270 :
    checkLocalSharpenedRow sharpenedStoredWitness 270 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 270
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow271 :
    checkLocalSharpenedRow sharpenedStoredWitness 271 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 271
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow272 :
    checkLocalSharpenedRow sharpenedStoredWitness 272 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 272
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow273 :
    checkLocalSharpenedRow sharpenedStoredWitness 273 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 273
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows264To273 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (264 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow264
  · exact sharpenedSourceRow265
  · exact sharpenedSourceRow266
  · exact sharpenedSourceRow267
  · exact sharpenedSourceRow268
  · exact sharpenedSourceRow269
  · exact sharpenedSourceRow270
  · exact sharpenedSourceRow271
  · exact sharpenedSourceRow272
  · exact sharpenedSourceRow273

#print axioms sharpenedSourceRows264To273

end PeriodicAcoustic.Class62
