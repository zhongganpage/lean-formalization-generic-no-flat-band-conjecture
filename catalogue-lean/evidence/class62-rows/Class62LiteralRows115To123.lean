import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups115 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4751764, 2375882, 2375882, 3027050, 1513525, 1513525, 5584230]

theorem sharpenedSourceRow115 :
    checkLocalSharpenedRow sharpenedStoredWitness 115 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 115
    (by decide) groups115 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups116 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4540574, 2270287, 2270287, 2898239, 1449120, 1449120, 5346604]

theorem sharpenedSourceRow116 :
    checkLocalSharpenedRow sharpenedStoredWitness 116 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 116
    (by decide) groups116 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups117 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4347358, 2173679, 2173679, 2779944, 1389972, 1389972, 5128375]

theorem sharpenedSourceRow117 :
    checkLocalSharpenedRow sharpenedStoredWitness 117 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 117
    (by decide) groups117 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups118 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4169915, 2084958, 2084958, 2670926, 1335463, 1335463, 4927262]

theorem sharpenedSourceRow118 :
    checkLocalSharpenedRow sharpenedStoredWitness 118 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 118
    (by decide) groups118 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups119 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4006389, 2003195, 2003195, 2570137, 1285069, 1285069, 4741328]

theorem sharpenedSourceRow119 :
    checkLocalSharpenedRow sharpenedStoredWitness 119 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 119
    (by decide) groups119 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups120 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [3855205, 1927603, 1927603, 2476677, 1238339, 1238339, 4568916]

theorem sharpenedSourceRow120 :
    checkLocalSharpenedRow sharpenedStoredWitness 120 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 120
    (by decide) groups120 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups121 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [3715015, 1857508, 1857508, 2389776, 1194888, 1194888, 4408603]

theorem sharpenedSourceRow121 :
    checkLocalSharpenedRow sharpenedStoredWitness 121 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 121
    (by decide) groups121 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups122 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [3584664, 1792332, 1792332, 2308767, 1154384, 1154384, 4259159]

theorem sharpenedSourceRow122 :
    checkLocalSharpenedRow sharpenedStoredWitness 122 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 122
    (by decide) groups122 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups123 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [3463150, 1731575, 1731575, 2233070, 1116535, 1116535, 4119514]

theorem sharpenedSourceRow123 :
    checkLocalSharpenedRow sharpenedStoredWitness 123 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 123
    (by decide) groups123 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows115To123 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (115 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow115
  · exact sharpenedSourceRow116
  · exact sharpenedSourceRow117
  · exact sharpenedSourceRow118
  · exact sharpenedSourceRow119
  · exact sharpenedSourceRow120
  · exact sharpenedSourceRow121
  · exact sharpenedSourceRow122
  · exact sharpenedSourceRow123

#print axioms sharpenedSourceRows115To123

end PeriodicAcoustic.Class62
