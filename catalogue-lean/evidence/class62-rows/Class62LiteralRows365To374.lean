import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups365 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1830388, 915194, 915194, 1233395, 616698, 616698, 9449854, 1718156, 1718156, 143812, 142514, 0, 0, 0, 17131, 8566, 8566, 6791631, 1198005, 2276444, 1138222, 1138222, 1512422, 756211, 756211, 45549232, 8281679, 8281679, 687394, 693190, 5239124, 2619562, 2619562, 3492750, 1746375, 1746375, 21836506]

theorem sharpenedSourceRow365 :
    checkLocalSharpenedRow sharpenedStoredWitness 365 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 365
    (by decide) groups365 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups366 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1736522, 868261, 868261, 1169468, 584734, 584734, 8965246, 1630045, 1630045, 136407, 135238, 0, 0, 0, 15460, 7730, 7730, 6443343, 1143591, 2165398, 1082699, 1082699, 1438898, 719449, 719449, 43327319, 7877695, 7877695, 653984, 659227, 4983557, 2491779, 2491779, 3322372, 1661186, 1661186, 20771310]

theorem sharpenedSourceRow366 :
    checkLocalSharpenedRow sharpenedStoredWitness 366 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 366
    (by decide) groups366 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups367 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1651813, 825907, 825907, 1111844, 555922, 555922, 8527917, 1550531, 1550531, 129727, 128670, 0, 0, 0, 14022, 7011, 7011, 6129033, 1093865, 2064682, 1032341, 1032341, 1372191, 686096, 686096, 41312094, 7511290, 7511290, 623672, 628437, 4751764, 2375882, 2375882, 3167843, 1583922, 1583922, 19805203]

theorem sharpenedSourceRow367 :
    checkLocalSharpenedRow sharpenedStoredWitness 367 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 367
    (by decide) groups367 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups368 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1574985, 787493, 787493, 1059634, 529817, 529817, 8131270, 1478413, 1478413, 123671, 122710, 0, 0, 0, 12775, 6388, 6388, 5843962, 1048251, 1972918, 986459, 986459, 1311394, 655697, 655697, 39476001, 7177455, 7177455, 596045, 600396, 4540574, 2270287, 2270287, 3027050, 1513525, 1513525, 18924972]

theorem sharpenedSourceRow368 :
    checkLocalSharpenedRow sharpenedStoredWitness 368 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 368
    (by decide) groups368 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups369 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1504986, 752493, 752493, 1012110, 506055, 506055, 7769880, 1412706, 1412706, 118155, 117277, 0, 0, 0, 11688, 5844, 5844, 5584230, 1006264, 1888964, 944482, 944482, 1255754, 627877, 627877, 37796172, 6872032, 6872032, 570763, 574750, 4347358, 2173679, 2173679, 2898239, 1449120, 1449120, 18119654]

theorem sharpenedSourceRow369 :
    checkLocalSharpenedRow sharpenedStoredWitness 369 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 369
    (by decide) groups369 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups370 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1440944, 720472, 720472, 968666, 484333, 484333, 7439247, 1352591, 1352591, 113110, 112306, 0, 0, 0, 10734, 5367, 5367, 5346604, 967490, 1811864, 905932, 905932, 1204644, 602322, 602322, 36253471, 6591541, 6591541, 547538, 551206, 4169915, 2084958, 2084958, 2779944, 1389972, 1389972, 17380076]

theorem sharpenedSourceRow370 :
    checkLocalSharpenedRow sharpenedStoredWitness 370 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 370
    (by decide) groups370 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups371 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1382130, 691065, 691065, 928800, 464400, 464400, 7135604, 1297383, 1297383, 108478, 107738, 0, 0, 0, 9892, 4946, 4946, 5128375, 931577, 1740810, 870405, 870405, 1157531, 578766, 578766, 34831766, 6333049, 6333049, 526130, 529515, 4006389, 2003195, 2003195, 2670926, 1335463, 1335463, 16698504]

theorem sharpenedSourceRow371 :
    checkLocalSharpenedRow sharpenedStoredWitness 371 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 371
    (by decide) groups371 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups372 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1327928, 663964, 663964, 892086, 446043, 446043, 6855777, 1246505, 1246505, 104211, 103528, 0, 0, 0, 9146, 4573, 4573, 4927262, 898221, 1675119, 837560, 837560, 1113964, 556982, 556982, 33517360, 6094066, 6094066, 506333, 509467, 3855205, 1927603, 1927603, 2570137, 1285069, 1285069, 16068372]

theorem sharpenedSourceRow372 :
    checkLocalSharpenedRow sharpenedStoredWitness 372 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 372
    (by decide) groups372 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups373 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1277818, 638909, 638909, 858166, 429083, 429083, 6597068, 1199467, 1199467, 100267, 99634, 0, 0, 0, 8481, 4241, 4241, 4741328, 867161, 1614206, 807103, 807103, 1073557, 536779, 536779, 32298547, 5872463, 5872463, 487971, 490882, 3715015, 1857508, 1857508, 2476677, 1238339, 1238339, 15484068]

theorem sharpenedSourceRow373 :
    checkLocalSharpenedRow sharpenedStoredWitness 373 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 373
    (by decide) groups373 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups374 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1231352, 615676, 615676, 826730, 413365, 413365, 6357175, 1155850, 1155850, 96610, 96022, 0, 0, 0, 7886, 3943, 3943, 4568916, 838168, 1557567, 778784, 778784, 1035979, 517990, 517990, 31165264, 5666412, 5666412, 470895, 473605, 3584664, 1792332, 1792332, 2389776, 1194888, 1194888, 14940767]

theorem sharpenedSourceRow374 :
    checkLocalSharpenedRow sharpenedStoredWitness 374 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 374
    (by decide) groups374 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows365To374 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (365 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow365
  · exact sharpenedSourceRow366
  · exact sharpenedSourceRow367
  · exact sharpenedSourceRow368
  · exact sharpenedSourceRow369
  · exact sharpenedSourceRow370
  · exact sharpenedSourceRow371
  · exact sharpenedSourceRow372
  · exact sharpenedSourceRow373
  · exact sharpenedSourceRow374

#print axioms sharpenedSourceRows365To374

end PeriodicAcoustic.Class62
