import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups254 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [30108815, 5474330, 5474330, 457503, 454974, 3463150, 1504768, 1731575, 752384, 1731575, 752384, 2308767, 1000942, 1154384, 500471, 1154384, 500471, 14434301, 811043, 0, 0, 0, 7351, 3676, 3676, 6134116, 1115294, 1115294, 92663, 93210, 1188147, 594074, 594074, 797517, 398759, 398759, 4408603]

theorem sharpenedSourceRow254 :
    checkLocalSharpenedRow sharpenedStoredWitness 254 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 254
    (by decide) groups254 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups255 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [31165264, 5666412, 5666412, 473605, 470895, 3584664, 1557567, 1792332, 778784, 1792332, 778784, 2389776, 1035979, 1194888, 517990, 1194888, 517990, 14940767, 838168, 0, 0, 0, 7886, 3943, 3943, 6357175, 1155850, 1155850, 96022, 96610, 1231352, 615676, 615676, 826730, 413365, 413365, 4568916]

theorem sharpenedSourceRow255 :
    checkLocalSharpenedRow sharpenedStoredWitness 255 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 255
    (by decide) groups255 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups256 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [32298547, 5872463, 5872463, 490882, 487971, 3715015, 1614206, 1857508, 807103, 1857508, 807103, 2476677, 1073557, 1238339, 536779, 1238339, 536779, 15484068, 867161, 0, 0, 0, 8481, 4241, 4241, 6597068, 1199467, 1199467, 99634, 100267, 1277818, 638909, 638909, 858166, 429083, 429083, 4741328]

theorem sharpenedSourceRow256 :
    checkLocalSharpenedRow sharpenedStoredWitness 256 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 256
    (by decide) groups256 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups257 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [33517360, 6094066, 6094066, 509467, 506333, 3855205, 1675119, 1927603, 837560, 1927603, 837560, 2570137, 1113964, 1285069, 556982, 1285069, 556982, 16068372, 898221, 0, 0, 0, 9146, 4573, 4573, 6855777, 1246505, 1246505, 103528, 104211, 1327928, 663964, 663964, 892086, 446043, 446043, 4927262]

theorem sharpenedSourceRow257 :
    checkLocalSharpenedRow sharpenedStoredWitness 257 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 257
    (by decide) groups257 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups258 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [34831766, 6333049, 6333049, 529515, 526130, 4006389, 1740810, 2003195, 870405, 2003195, 870405, 2670926, 1157531, 1335463, 578766, 1335463, 578766, 16698504, 931577, 0, 0, 0, 9892, 4946, 4946, 7135604, 1297383, 1297383, 107738, 108478, 1382130, 691065, 691065, 928800, 464400, 464400, 5128375]

theorem sharpenedSourceRow258 :
    checkLocalSharpenedRow sharpenedStoredWitness 258 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 258
    (by decide) groups258 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups259 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [36253471, 6591541, 6591541, 551206, 547538, 4169915, 1811864, 2084958, 905932, 2084958, 905932, 2779944, 1204644, 1389972, 602322, 1389972, 602322, 17380076, 967490, 0, 0, 0, 10734, 5367, 5367, 7439247, 1352591, 1352591, 112306, 113110, 1440944, 720472, 720472, 968666, 484333, 484333, 5346604]

theorem sharpenedSourceRow259 :
    checkLocalSharpenedRow sharpenedStoredWitness 259 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 259
    (by decide) groups259 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups260 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [37796172, 6872032, 6872032, 574750, 570763, 4347358, 1888964, 2173679, 944482, 2173679, 944482, 2898239, 1255754, 1449120, 627877, 1449120, 627877, 18119654, 1006264, 0, 0, 0, 11688, 5844, 5844, 7769880, 1412706, 1412706, 117277, 118155, 1504986, 752493, 752493, 1012110, 506055, 506055, 5584230]

theorem sharpenedSourceRow260 :
    checkLocalSharpenedRow sharpenedStoredWitness 260 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 260
    (by decide) groups260 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups261 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [39476001, 7177455, 7177455, 600396, 596045, 4540574, 1972918, 2270287, 986459, 2270287, 986459, 3027050, 1311394, 1513525, 655697, 1513525, 655697, 18924972, 1048251, 0, 0, 0, 12775, 6388, 6388, 8131270, 1478413, 1478413, 122710, 123671, 1574985, 787493, 787493, 1059634, 529817, 529817, 5843962]

theorem sharpenedSourceRow261 :
    checkLocalSharpenedRow sharpenedStoredWitness 261 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 261
    (by decide) groups261 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups262 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [41312094, 7511290, 7511290, 628437, 623672, 4751764, 2064682, 2375882, 1032341, 2375882, 1032341, 3167843, 1372191, 1583922, 686096, 1583922, 686096, 19805203, 1093865, 0, 0, 0, 14022, 7011, 7011, 8527917, 1550531, 1550531, 128670, 129727, 1651813, 825907, 825907, 1111844, 555922, 555922, 6129033]

theorem sharpenedSourceRow262 :
    checkLocalSharpenedRow sharpenedStoredWitness 262 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 262
    (by decide) groups262 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups263 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [43327319, 7877695, 7877695, 659227, 653984, 4983557, 2165398, 2491779, 1082699, 2491779, 1082699, 3322372, 1438898, 1661186, 719449, 1661186, 719449, 20771310, 1143591, 0, 0, 0, 15460, 7730, 7730, 8965246, 1630045, 1630045, 135238, 136407, 1736522, 868261, 868261, 1169468, 584734, 584734, 6443343]

theorem sharpenedSourceRow263 :
    checkLocalSharpenedRow sharpenedStoredWitness 263 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 263
    (by decide) groups263 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows254To263 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (254 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow254
  · exact sharpenedSourceRow255
  · exact sharpenedSourceRow256
  · exact sharpenedSourceRow257
  · exact sharpenedSourceRow258
  · exact sharpenedSourceRow259
  · exact sharpenedSourceRow260
  · exact sharpenedSourceRow261
  · exact sharpenedSourceRow262
  · exact sharpenedSourceRow263

#print axioms sharpenedSourceRows254To263

end PeriodicAcoustic.Class62
