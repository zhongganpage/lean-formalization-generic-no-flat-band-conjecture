import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups307 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [37796172, 6872032, 6872032, 570763, 574750, 4347358, 1888964, 2173679, 944482, 2173679, 944482, 2898239, 1262591, 1449120, 631296, 1449120, 631296, 18119654, 1114281, 0, 0, 0, 10734, 5367, 5367, 7135604, 1297383, 1297383, 108478, 107738, 1382130, 691065, 691065, 914652, 457326, 457326, 5128375]

theorem sharpenedSourceRow307 :
    checkLocalSharpenedRow sharpenedStoredWitness 307 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 307
    (by decide) groups307 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups308 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [36253471, 6591541, 6591541, 547538, 551206, 4169915, 1811864, 2084958, 905932, 2084958, 905932, 2779944, 1210933, 1389972, 605467, 1389972, 605467, 17380076, 1066855, 0, 0, 0, 9892, 4946, 4946, 6855777, 1246505, 1246505, 104211, 103528, 1327928, 663964, 663964, 879028, 439514, 439514, 4927262]

theorem sharpenedSourceRow308 :
    checkLocalSharpenedRow sharpenedStoredWitness 308 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 308
    (by decide) groups308 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups309 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [34831766, 6333049, 6333049, 526130, 529515, 4006389, 1740810, 2003195, 870405, 2003195, 870405, 2670926, 1163336, 1335463, 581668, 1335463, 581668, 16698504, 1023290, 0, 0, 0, 9146, 4573, 4573, 6597068, 1199467, 1199467, 100267, 99634, 1277818, 638909, 638909, 846076, 423038, 423038, 4741328]

theorem sharpenedSourceRow309 :
    checkLocalSharpenedRow sharpenedStoredWitness 309 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 309
    (by decide) groups309 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups310 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [33517360, 6094066, 6094066, 506333, 509467, 3855205, 1675119, 1927603, 837560, 1927603, 837560, 2570137, 1119338, 1285069, 559669, 1285069, 559669, 16068372, 983134, 0, 0, 0, 8481, 4241, 4241, 6357175, 1155850, 1155850, 96610, 96022, 1231352, 615676, 615676, 815505, 407753, 407753, 4568916]

theorem sharpenedSourceRow310 :
    checkLocalSharpenedRow sharpenedStoredWitness 310 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 310
    (by decide) groups310 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups311 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [32298547, 5872463, 5872463, 487971, 490882, 3715015, 1614206, 1857508, 807103, 1857508, 807103, 2476677, 1078547, 1238339, 539274, 1238339, 539274, 15484068, 946002, 0, 0, 0, 7886, 3943, 3943, 6134116, 1115294, 1115294, 93210, 92663, 1188147, 594074, 594074, 787067, 393534, 393534, 4408603]

theorem sharpenedSourceRow311 :
    checkLocalSharpenedRow sharpenedStoredWitness 311 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 311
    (by decide) groups311 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups312 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [31165264, 5666412, 5666412, 470895, 473605, 3584664, 1557567, 1792332, 778784, 1792332, 778784, 2389776, 1040625, 1194888, 520313, 1194888, 520313, 14940767, 911567, 0, 0, 0, 7351, 3676, 3676, 5926180, 1077488, 1077488, 90042, 89531, 1147870, 573935, 573935, 760546, 380273, 380273, 4259159]

theorem sharpenedSourceRow312 :
    checkLocalSharpenedRow sharpenedStoredWitness 312 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 312
    (by decide) groups312 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows307To312 (j : Fin 6) :
    checkLocalSharpenedRow sharpenedStoredWitness (307 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow307
  · exact sharpenedSourceRow308
  · exact sharpenedSourceRow309
  · exact sharpenedSourceRow310
  · exact sharpenedSourceRow311
  · exact sharpenedSourceRow312

#print axioms sharpenedSourceRows307To312

end PeriodicAcoustic.Class62
