import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups65 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [3584664, 1792332, 1792332, 2476677, 1238339, 1238339, 4568916]

theorem sharpenedSourceRow65 :
    checkLocalSharpenedRow sharpenedStoredWitness 65 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 65
    (by decide) groups65 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups66 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [3715015, 1857508, 1857508, 2570137, 1285069, 1285069, 4741328]

theorem sharpenedSourceRow66 :
    checkLocalSharpenedRow sharpenedStoredWitness 66 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 66
    (by decide) groups66 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups67 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [3855205, 1927603, 1927603, 2670926, 1335463, 1335463, 4927262]

theorem sharpenedSourceRow67 :
    checkLocalSharpenedRow sharpenedStoredWitness 67 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 67
    (by decide) groups67 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups68 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4006389, 2003195, 2003195, 2779944, 1389972, 1389972, 5128375]

theorem sharpenedSourceRow68 :
    checkLocalSharpenedRow sharpenedStoredWitness 68 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 68
    (by decide) groups68 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups69 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4169915, 2084958, 2084958, 2898239, 1449120, 1449120, 5346604]

theorem sharpenedSourceRow69 :
    checkLocalSharpenedRow sharpenedStoredWitness 69 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 69
    (by decide) groups69 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups70 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4347358, 2173679, 2173679, 3027050, 1513525, 1513525, 5584230]

theorem sharpenedSourceRow70 :
    checkLocalSharpenedRow sharpenedStoredWitness 70 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 70
    (by decide) groups70 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups71 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4540574, 2270287, 2270287, 3167843, 1583922, 1583922, 5843962]

theorem sharpenedSourceRow71 :
    checkLocalSharpenedRow sharpenedStoredWitness 71 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 71
    (by decide) groups71 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups72 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4751764, 2375882, 2375882, 3322372, 1661186, 1661186, 6129033]

theorem sharpenedSourceRow72 :
    checkLocalSharpenedRow sharpenedStoredWitness 72 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 72
    (by decide) groups72 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups73 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4983557, 2491779, 2491779, 3492750, 1746375, 1746375, 6443343]

theorem sharpenedSourceRow73 :
    checkLocalSharpenedRow sharpenedStoredWitness 73 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 73
    (by decide) groups73 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups74 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [5239124, 2619562, 2619562, 3681547, 1840774, 1840774, 6791631]

theorem sharpenedSourceRow74 :
    checkLocalSharpenedRow sharpenedStoredWitness 74 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 74
    (by decide) groups74 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows65To74 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (65 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow65
  · exact sharpenedSourceRow66
  · exact sharpenedSourceRow67
  · exact sharpenedSourceRow68
  · exact sharpenedSourceRow69
  · exact sharpenedSourceRow70
  · exact sharpenedSourceRow71
  · exact sharpenedSourceRow72
  · exact sharpenedSourceRow73
  · exact sharpenedSourceRow74

#print axioms sharpenedSourceRows65To74

end PeriodicAcoustic.Class62
