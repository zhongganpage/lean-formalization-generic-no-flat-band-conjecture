import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups390 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4920034, 0, 0, 0, 15460, 7730, 7730, 8965246, 1630045, 1630045, 143812, 128670, 2276444, 1138222, 1138222, 1604904, 802452, 802452, 1526790, 848591, 424296, 424296, 536716, 268358, 268358]

theorem sharpenedSourceRow390 :
    checkLocalSharpenedRow sharpenedStoredWitness 390 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 390
    (by decide) groups390 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups391 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [5179071, 0, 0, 0, 17131, 8566, 8566, 9449854, 1718156, 1718156, 152067, 135238, 2399495, 1199748, 1199748, 1696914, 848457, 848457, 1609319, 897082, 448541, 448541, 565727, 282864, 282864]

theorem sharpenedSourceRow391 :
    checkLocalSharpenedRow sharpenedStoredWitness 391 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 391
    (by decide) groups391 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups392 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [5466922, 0, 0, 0, 19089, 9545, 9545, 9989846, 1816336, 1816336, 45880, 142514, 2536609, 1268305, 1268305, 183520, 91760, 91760, 1701280, 0, 0, 0, 598055, 299028, 299028]

theorem sharpenedSourceRow392 :
    checkLocalSharpenedRow sharpenedStoredWitness 392 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 392
    (by decide) groups392 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups393 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [2930465, 0, 0, 0, 353137, 176569, 176569, 0, 0, 0, 0, 169880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow393 :
    checkLocalSharpenedRow sharpenedStoredWitness 393 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 393
    (by decide) groups393 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow394 :
    checkLocalSharpenedRow sharpenedStoredWitness 394 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 394
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow395 :
    checkLocalSharpenedRow sharpenedStoredWitness 395 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 395
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow396 :
    checkLocalSharpenedRow sharpenedStoredWitness 396 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 396
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow397 :
    checkLocalSharpenedRow sharpenedStoredWitness 397 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 397
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow398 :
    checkLocalSharpenedRow sharpenedStoredWitness 398 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 398
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow399 :
    checkLocalSharpenedRow sharpenedStoredWitness 399 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 399
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows390To399 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (390 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow390
  · exact sharpenedSourceRow391
  · exact sharpenedSourceRow392
  · exact sharpenedSourceRow393
  · exact sharpenedSourceRow394
  · exact sharpenedSourceRow395
  · exact sharpenedSourceRow396
  · exact sharpenedSourceRow397
  · exact sharpenedSourceRow398
  · exact sharpenedSourceRow399

#print axioms sharpenedSourceRows390To399

end PeriodicAcoustic.Class62
