import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups556 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [6443343, 4983557, 2491779, 2491779, 3492750, 1746375, 1746375]

theorem sharpenedSourceRow556 :
    checkLocalSharpenedRow sharpenedStoredWitness 556 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 556
    (by decide) groups556 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups557 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [6129033, 4751764, 2375882, 2375882, 3322372, 1661186, 1661186]

theorem sharpenedSourceRow557 :
    checkLocalSharpenedRow sharpenedStoredWitness 557 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 557
    (by decide) groups557 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups558 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [5843962, 4540574, 2270287, 2270287, 3167843, 1583922, 1583922]

theorem sharpenedSourceRow558 :
    checkLocalSharpenedRow sharpenedStoredWitness 558 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 558
    (by decide) groups558 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups559 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [5584230, 4347358, 2173679, 2173679, 3027050, 1513525, 1513525]

theorem sharpenedSourceRow559 :
    checkLocalSharpenedRow sharpenedStoredWitness 559 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 559
    (by decide) groups559 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups560 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [5346604, 4169915, 2084958, 2084958, 2898239, 1449120, 1449120]

theorem sharpenedSourceRow560 :
    checkLocalSharpenedRow sharpenedStoredWitness 560 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 560
    (by decide) groups560 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups561 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [5128375, 4006389, 2003195, 2003195, 2779944, 1389972, 1389972]

theorem sharpenedSourceRow561 :
    checkLocalSharpenedRow sharpenedStoredWitness 561 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 561
    (by decide) groups561 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups562 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4927262, 3855205, 1927603, 1927603, 2670926, 1335463, 1335463]

theorem sharpenedSourceRow562 :
    checkLocalSharpenedRow sharpenedStoredWitness 562 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 562
    (by decide) groups562 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups563 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4741328, 3715015, 1857508, 1857508, 2570137, 1285069, 1285069]

theorem sharpenedSourceRow563 :
    checkLocalSharpenedRow sharpenedStoredWitness 563 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 563
    (by decide) groups563 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups564 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [4568916, 3584664, 1792332, 1792332, 2476677, 1238339, 1238339]

theorem sharpenedSourceRow564 :
    checkLocalSharpenedRow sharpenedStoredWitness 564 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 564
    (by decide) groups564 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows556To564 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (556 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow556
  · exact sharpenedSourceRow557
  · exact sharpenedSourceRow558
  · exact sharpenedSourceRow559
  · exact sharpenedSourceRow560
  · exact sharpenedSourceRow561
  · exact sharpenedSourceRow562
  · exact sharpenedSourceRow563
  · exact sharpenedSourceRow564

#print axioms sharpenedSourceRows556To564

end PeriodicAcoustic.Class62
