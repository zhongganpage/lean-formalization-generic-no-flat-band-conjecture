import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups506 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4119514, 3463150, 1731575, 1731575, 2233070, 1116535, 1116535]

theorem sharpenedSourceRow506 :
    checkLocalSharpenedRow sharpenedStoredWitness 506 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 506
    (by decide) groups506 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups507 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4259159, 3584664, 1792332, 1792332, 2308767, 1154384, 1154384]

theorem sharpenedSourceRow507 :
    checkLocalSharpenedRow sharpenedStoredWitness 507 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 507
    (by decide) groups507 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups508 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4408603, 3715015, 1857508, 1857508, 2389776, 1194888, 1194888]

theorem sharpenedSourceRow508 :
    checkLocalSharpenedRow sharpenedStoredWitness 508 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 508
    (by decide) groups508 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups509 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4568916, 3855205, 1927603, 1927603, 2476677, 1238339, 1238339]

theorem sharpenedSourceRow509 :
    checkLocalSharpenedRow sharpenedStoredWitness 509 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 509
    (by decide) groups509 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups510 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4741328, 4006389, 2003195, 2003195, 2570137, 1285069, 1285069]

theorem sharpenedSourceRow510 :
    checkLocalSharpenedRow sharpenedStoredWitness 510 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 510
    (by decide) groups510 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups511 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4927262, 4169915, 2084958, 2084958, 2670926, 1335463, 1335463]

theorem sharpenedSourceRow511 :
    checkLocalSharpenedRow sharpenedStoredWitness 511 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 511
    (by decide) groups511 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups512 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [5128375, 4347358, 2173679, 2173679, 2779944, 1389972, 1389972]

theorem sharpenedSourceRow512 :
    checkLocalSharpenedRow sharpenedStoredWitness 512 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 512
    (by decide) groups512 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups513 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [5346604, 4540574, 2270287, 2270287, 2898239, 1449120, 1449120]

theorem sharpenedSourceRow513 :
    checkLocalSharpenedRow sharpenedStoredWitness 513 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 513
    (by decide) groups513 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups514 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [5584230, 4751764, 2375882, 2375882, 3027050, 1513525, 1513525]

theorem sharpenedSourceRow514 :
    checkLocalSharpenedRow sharpenedStoredWitness 514 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 514
    (by decide) groups514 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups515 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [5843962, 4983557, 2491779, 2491779, 3167843, 1583922, 1583922]

theorem sharpenedSourceRow515 :
    checkLocalSharpenedRow sharpenedStoredWitness 515 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 515
    (by decide) groups515 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows506To515 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (506 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow506
  · exact sharpenedSourceRow507
  · exact sharpenedSourceRow508
  · exact sharpenedSourceRow509
  · exact sharpenedSourceRow510
  · exact sharpenedSourceRow511
  · exact sharpenedSourceRow512
  · exact sharpenedSourceRow513
  · exact sharpenedSourceRow514
  · exact sharpenedSourceRow515

#print axioms sharpenedSourceRows506To515

end PeriodicAcoustic.Class62
