import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups317 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1147870, 573935, 573935, 760546, 380273, 380273, 5926180, 1077488, 1077488, 89531, 90042, 0, 0, 0, 7351, 3676, 3676, 4259159, 911567, 1557567, 778784, 778784, 1040625, 520313, 520313, 31165264, 5666412, 5666412, 473605, 470895, 3584664, 1792332, 1792332, 2389776, 1194888, 1194888, 14940767]

theorem sharpenedSourceRow317 :
    checkLocalSharpenedRow sharpenedStoredWitness 317 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 317
    (by decide) groups317 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups318 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1188147, 594074, 594074, 787067, 393534, 393534, 6134116, 1115294, 1115294, 92663, 93210, 0, 0, 0, 7886, 3943, 3943, 4408603, 946002, 1614206, 807103, 807103, 1078547, 539274, 539274, 32298547, 5872463, 5872463, 490882, 487971, 3715015, 1857508, 1857508, 2476677, 1238339, 1238339, 15484068]

theorem sharpenedSourceRow318 :
    checkLocalSharpenedRow sharpenedStoredWitness 318 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 318
    (by decide) groups318 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups319 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1231352, 615676, 615676, 815505, 407753, 407753, 6357175, 1155850, 1155850, 96022, 96610, 0, 0, 0, 8481, 4241, 4241, 4568916, 983134, 1675119, 837560, 837560, 1119338, 559669, 559669, 33517360, 6094066, 6094066, 509467, 506333, 3855205, 1927603, 1927603, 2570137, 1285069, 1285069, 16068372]

theorem sharpenedSourceRow319 :
    checkLocalSharpenedRow sharpenedStoredWitness 319 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 319
    (by decide) groups319 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups320 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1277818, 638909, 638909, 846076, 423038, 423038, 6597068, 1199467, 1199467, 99634, 100267, 0, 0, 0, 9146, 4573, 4573, 4741328, 1023290, 1740810, 870405, 870405, 1163336, 581668, 581668, 34831766, 6333049, 6333049, 529515, 526130, 4006389, 2003195, 2003195, 2670926, 1335463, 1335463, 16698504]

theorem sharpenedSourceRow320 :
    checkLocalSharpenedRow sharpenedStoredWitness 320 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 320
    (by decide) groups320 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups321 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1327928, 663964, 663964, 879028, 439514, 439514, 6855777, 1246505, 1246505, 103528, 104211, 0, 0, 0, 9892, 4946, 4946, 4927262, 1066855, 1811864, 905932, 905932, 1210933, 605467, 605467, 36253471, 6591541, 6591541, 551206, 547538, 4169915, 2084958, 2084958, 2779944, 1389972, 1389972, 17380076]

theorem sharpenedSourceRow321 :
    checkLocalSharpenedRow sharpenedStoredWitness 321 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 321
    (by decide) groups321 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups322 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1382130, 691065, 691065, 914652, 457326, 457326, 7135604, 1297383, 1297383, 107738, 108478, 0, 0, 0, 10734, 5367, 5367, 5128375, 1114281, 1888964, 944482, 944482, 1262591, 631296, 631296, 37796172, 6872032, 6872032, 574750, 570763, 4347358, 2173679, 2173679, 2898239, 1449120, 1449120, 18119654]

theorem sharpenedSourceRow322 :
    checkLocalSharpenedRow sharpenedStoredWitness 322 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 322
    (by decide) groups322 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups323 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1440944, 720472, 720472, 953286, 476643, 476643, 7439247, 1352591, 1352591, 112306, 113110, 0, 0, 0, 11688, 5844, 5844, 5346604, 1166103, 1972918, 986459, 986459, 1318853, 659427, 659427, 39476001, 7177455, 7177455, 600396, 596045, 4540574, 2270287, 2270287, 3027050, 1513525, 1513525, 18924972]

theorem sharpenedSourceRow323 :
    checkLocalSharpenedRow sharpenedStoredWitness 323 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 323
    (by decide) groups323 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups324 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1504986, 752493, 752493, 995329, 497665, 497665, 7769880, 1412706, 1412706, 117277, 118155, 0, 0, 0, 12775, 6388, 6388, 5584230, 1222959, 2064682, 1032341, 1032341, 1380361, 690181, 690181, 41312094, 7511290, 7511290, 628437, 623672, 4751764, 2375882, 2375882, 3167843, 1583922, 1583922, 19805203]

theorem sharpenedSourceRow324 :
    checkLocalSharpenedRow sharpenedStoredWitness 324 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 324
    (by decide) groups324 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups325 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1574985, 787493, 787493, 1041253, 520627, 520627, 8131270, 1478413, 1478413, 122710, 123671, 0, 0, 0, 14022, 7011, 7011, 5843962, 1285618, 2165398, 1082699, 1082699, 1447887, 723944, 723944, 43327319, 7877695, 7877695, 659227, 653984, 4983557, 2491779, 2491779, 3322372, 1661186, 1661186, 20771310]

theorem sharpenedSourceRow325 :
    checkLocalSharpenedRow sharpenedStoredWitness 325 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 325
    (by decide) groups325 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups326 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1651813, 825907, 825907, 1091620, 545810, 545810, 8527917, 1550531, 1550531, 128670, 129727, 0, 0, 0, 15460, 7730, 7730, 6129033, 1355011, 2276444, 1138222, 1138222, 1522358, 761179, 761179, 45549232, 8281679, 8281679, 693190, 687394, 5239124, 2619562, 2619562, 3492750, 1746375, 1746375, 21836506]

theorem sharpenedSourceRow326 :
    checkLocalSharpenedRow sharpenedStoredWitness 326 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 326
    (by decide) groups326 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows317To326 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (317 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow317
  · exact sharpenedSourceRow318
  · exact sharpenedSourceRow319
  · exact sharpenedSourceRow320
  · exact sharpenedSourceRow321
  · exact sharpenedSourceRow322
  · exact sharpenedSourceRow323
  · exact sharpenedSourceRow324
  · exact sharpenedSourceRow325
  · exact sharpenedSourceRow326

#print axioms sharpenedSourceRows317To326

end PeriodicAcoustic.Class62
