import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups302 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [48011353, 8729337, 8729337, 724402, 730844, 5522320, 2399495, 2761160, 1199748, 2761160, 1199748, 3681547, 1604904, 1840774, 802452, 1840774, 802452, 23016857, 1432281, 0, 0, 0, 17131, 8566, 8566, 8965246, 1630045, 1630045, 136407, 135238, 1736522, 868261, 868261, 1147111, 573556, 573556, 6443343]

theorem sharpenedSourceRow302 :
    checkLocalSharpenedRow sharpenedStoredWitness 302 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 302
    (by decide) groups302 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups303 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [45549232, 8281679, 8281679, 687394, 693190, 5239124, 2276444, 2619562, 1138222, 2619562, 1138222, 3492750, 1522358, 1746375, 761179, 1746375, 761179, 21836506, 1355011, 0, 0, 0, 15460, 7730, 7730, 8527917, 1550531, 1550531, 129727, 128670, 1651813, 825907, 825907, 1091620, 545810, 545810, 6129033]

theorem sharpenedSourceRow303 :
    checkLocalSharpenedRow sharpenedStoredWitness 303 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 303
    (by decide) groups303 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups304 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [43327319, 7877695, 7877695, 653984, 659227, 4983557, 2165398, 2491779, 1082699, 2491779, 1082699, 3322372, 1447887, 1661186, 723944, 1661186, 723944, 20771310, 1285618, 0, 0, 0, 14022, 7011, 7011, 8131270, 1478413, 1478413, 123671, 122710, 1574985, 787493, 787493, 1041253, 520627, 520627, 5843962]

theorem sharpenedSourceRow304 :
    checkLocalSharpenedRow sharpenedStoredWitness 304 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 304
    (by decide) groups304 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups305 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [41312094, 7511290, 7511290, 623672, 628437, 4751764, 2064682, 2375882, 1032341, 2375882, 1032341, 3167843, 1380361, 1583922, 690181, 1583922, 690181, 19805203, 1222959, 0, 0, 0, 12775, 6388, 6388, 7769880, 1412706, 1412706, 118155, 117277, 1504986, 752493, 752493, 995329, 497665, 497665, 5584230]

theorem sharpenedSourceRow305 :
    checkLocalSharpenedRow sharpenedStoredWitness 305 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 305
    (by decide) groups305 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups306 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [39476001, 7177455, 7177455, 596045, 600396, 4540574, 1972918, 2270287, 986459, 2270287, 986459, 3027050, 1318853, 1513525, 659427, 1513525, 659427, 18924972, 1166103, 0, 0, 0, 11688, 5844, 5844, 7439247, 1352591, 1352591, 113110, 112306, 1440944, 720472, 720472, 953286, 476643, 476643, 5346604]

theorem sharpenedSourceRow306 :
    checkLocalSharpenedRow sharpenedStoredWitness 306 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 306
    (by decide) groups306 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows302To306 (j : Fin 5) :
    checkLocalSharpenedRow sharpenedStoredWitness (302 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow302
  · exact sharpenedSourceRow303
  · exact sharpenedSourceRow304
  · exact sharpenedSourceRow305
  · exact sharpenedSourceRow306

#print axioms sharpenedSourceRows302To306

end PeriodicAcoustic.Class62
