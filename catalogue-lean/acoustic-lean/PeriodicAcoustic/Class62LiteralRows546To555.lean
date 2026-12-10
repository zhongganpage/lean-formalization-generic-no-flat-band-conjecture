import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow546 :
    checkLocalSharpenedRow sharpenedStoredWitness 546 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 546
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow547 :
    checkLocalSharpenedRow sharpenedStoredWitness 547 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 547
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow548 :
    checkLocalSharpenedRow sharpenedStoredWitness 548 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 548
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow549 :
    checkLocalSharpenedRow sharpenedStoredWitness 549 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 549
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow550 :
    checkLocalSharpenedRow sharpenedStoredWitness 550 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 550
    (by decide) (by decide) (by decide +kernel)

private def groups551 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow551 :
    checkLocalSharpenedRow sharpenedStoredWitness 551 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 551
    (by decide) groups551 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups552 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow552 :
    checkLocalSharpenedRow sharpenedStoredWitness 552 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 552
    (by decide) groups552 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups553 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [0, 5837881, 2918941, 2918941, 0, 0, 0]

theorem sharpenedSourceRow553 :
    checkLocalSharpenedRow sharpenedStoredWitness 553 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 553
    (by decide) groups553 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups554 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [7179725, 5522320, 2761160, 2761160, 3891921, 1945961, 1945961]

theorem sharpenedSourceRow554 :
    checkLocalSharpenedRow sharpenedStoredWitness 554 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 554
    (by decide) groups554 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups555 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [6791631, 5239124, 2619562, 2619562, 3681547, 1840774, 1840774]

theorem sharpenedSourceRow555 :
    checkLocalSharpenedRow sharpenedStoredWitness 555 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 555
    (by decide) groups555 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows546To555 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (546 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow546
  · exact sharpenedSourceRow547
  · exact sharpenedSourceRow548
  · exact sharpenedSourceRow549
  · exact sharpenedSourceRow550
  · exact sharpenedSourceRow551
  · exact sharpenedSourceRow552
  · exact sharpenedSourceRow553
  · exact sharpenedSourceRow554
  · exact sharpenedSourceRow555

#print axioms sharpenedSourceRows546To555

end PeriodicAcoustic.Class62
