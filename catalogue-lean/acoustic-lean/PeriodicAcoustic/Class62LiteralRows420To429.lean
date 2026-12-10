import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow420 :
    checkLocalSharpenedRow sharpenedStoredWitness 420 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 420
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow421 :
    checkLocalSharpenedRow sharpenedStoredWitness 421 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 421
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow422 :
    checkLocalSharpenedRow sharpenedStoredWitness 422 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 422
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow423 :
    checkLocalSharpenedRow sharpenedStoredWitness 423 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 423
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow424 :
    checkLocalSharpenedRow sharpenedStoredWitness 424 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 424
    (by decide) (by decide) (by decide +kernel)

private def groups425 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow425 :
    checkLocalSharpenedRow sharpenedStoredWitness 425 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 425
    (by decide) groups425 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups426 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 169880, 0, 0, 0, 0, 1804906, 902453, 902453, 0, 897082, 448541, 448541, 0, 0, 0]

theorem sharpenedSourceRow426 :
    checkLocalSharpenedRow sharpenedStoredWitness 426 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 426
    (by decide) groups426 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups427 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [2713899, 0, 0, 0, 353137, 176569, 176569, 9989846, 1816336, 1816336, 142514, 45880, 2536609, 1268305, 1268305, 1593862, 796931, 796931, 1701280, 848591, 424296, 424296, 598055, 299028, 299028]

theorem sharpenedSourceRow427 :
    checkLocalSharpenedRow sharpenedStoredWitness 427 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 427
    (by decide) groups427 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups428 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [5478669, 0, 0, 0, 19089, 9545, 9545, 9449854, 1718156, 1718156, 135238, 152067, 2399495, 1199748, 1199748, 1512422, 756211, 756211, 1609319, 805073, 402537, 402537, 565727, 282864, 282864]

theorem sharpenedSourceRow428 :
    checkLocalSharpenedRow sharpenedStoredWitness 428 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 428
    (by decide) groups428 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups429 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [5189613, 0, 0, 0, 17131, 8566, 8566, 8965246, 1630045, 1630045, 128670, 143812, 2276444, 1138222, 1138222, 1438898, 719449, 719449, 1526790, 765801, 382901, 382901, 536716, 268358, 268358]

theorem sharpenedSourceRow429 :
    checkLocalSharpenedRow sharpenedStoredWitness 429 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 429
    (by decide) groups429 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows420To429 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (420 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow420
  · exact sharpenedSourceRow421
  · exact sharpenedSourceRow422
  · exact sharpenedSourceRow423
  · exact sharpenedSourceRow424
  · exact sharpenedSourceRow425
  · exact sharpenedSourceRow426
  · exact sharpenedSourceRow427
  · exact sharpenedSourceRow428
  · exact sharpenedSourceRow429

#print axioms sharpenedSourceRows420To429

end PeriodicAcoustic.Class62
