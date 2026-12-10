import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups327 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1736522, 868261, 868261, 1147111, 573556, 573556, 8965246, 1630045, 1630045, 135238, 136407, 0, 0, 0, 17131, 8566, 8566, 6443343, 1432281, 2399495, 1199748, 1199748, 1604904, 802452, 802452, 48011353, 8729337, 8729337, 730844, 724402, 5522320, 2761160, 2761160, 3681547, 1840774, 1840774, 23016857]

theorem sharpenedSourceRow327 :
    checkLocalSharpenedRow sharpenedStoredWitness 327 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 327
    (by decide) groups327 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups328 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1830388, 915194, 915194, 1208547, 604274, 604274, 9449854, 1718156, 1718156, 142514, 143812, 0, 0, 0, 19089, 9545, 9545, 6791631, 1518842, 2536609, 1268305, 1268305, 1696914, 848457, 848457, 50754859, 9228157, 9228157, 707700, 765623, 5837881, 2918941, 2918941, 3891921, 1945961, 1945961, 24332106]

theorem sharpenedSourceRow328 :
    checkLocalSharpenedRow sharpenedStoredWitness 328 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 328
    (by decide) groups328 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups329 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1934981, 967491, 967491, 1276940, 638470, 638470, 9989846, 1816336, 1816336, 169880, 152067, 0, 0, 0, 353137, 176569, 176569, 7179725, 1701280, 0, 0, 0, 183520, 91760, 91760, 0, 0, 0, 0, 77700, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow329 :
    checkLocalSharpenedRow sharpenedStoredWitness 329 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 329
    (by decide) groups329 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups330 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [0, 0, 0, 310800, 155400, 155400, 0, 0, 0, 0, 45880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow330 :
    checkLocalSharpenedRow sharpenedStoredWitness 330 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 330
    (by decide) groups330 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow331 :
    checkLocalSharpenedRow sharpenedStoredWitness 331 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 331
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow332 :
    checkLocalSharpenedRow sharpenedStoredWitness 332 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 332
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow333 :
    checkLocalSharpenedRow sharpenedStoredWitness 333 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 333
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow334 :
    checkLocalSharpenedRow sharpenedStoredWitness 334 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 334
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow335 :
    checkLocalSharpenedRow sharpenedStoredWitness 335 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 335
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow336 :
    checkLocalSharpenedRow sharpenedStoredWitness 336 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 336
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows327To336 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (327 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow327
  · exact sharpenedSourceRow328
  · exact sharpenedSourceRow329
  · exact sharpenedSourceRow330
  · exact sharpenedSourceRow331
  · exact sharpenedSourceRow332
  · exact sharpenedSourceRow333
  · exact sharpenedSourceRow334
  · exact sharpenedSourceRow335
  · exact sharpenedSourceRow336

#print axioms sharpenedSourceRows327To336

end PeriodicAcoustic.Class62
