import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups430 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4929548, 0, 0, 0, 15460, 7730, 7730, 8527917, 1550531, 1550531, 122710, 136407, 2165398, 1082699, 1082699, 1372191, 686096, 686096, 1452313, 730183, 365092, 365092, 510534, 255267, 255267]

theorem sharpenedSourceRow430 :
    checkLocalSharpenedRow sharpenedStoredWitness 430 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 430
    (by decide) groups430 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups431 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4694318, 0, 0, 0, 14022, 7011, 7011, 8131270, 1478413, 1478413, 117277, 129727, 2064682, 1032341, 1032341, 1311394, 655697, 655697, 1384763, 697730, 348865, 348865, 486789, 243395, 243395]

theorem sharpenedSourceRow431 :
    checkLocalSharpenedRow sharpenedStoredWitness 431 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 431
    (by decide) groups431 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups432 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4480526, 0, 0, 0, 12775, 6388, 6388, 7769880, 1412706, 1412706, 112306, 123671, 1972918, 986459, 986459, 1255754, 627877, 627877, 1323218, 668040, 334020, 334020, 465154, 232577, 232577]

theorem sharpenedSourceRow432 :
    checkLocalSharpenedRow sharpenedStoredWitness 432 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 432
    (by decide) groups432 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups433 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4285368, 0, 0, 0, 11688, 5844, 5844, 7439247, 1352591, 1352591, 107738, 118155, 1888964, 944482, 944482, 1204644, 602322, 602322, 1266911, 640773, 320387, 320387, 445360, 222680, 222680]

theorem sharpenedSourceRow433 :
    checkLocalSharpenedRow sharpenedStoredWitness 433 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 433
    (by decide) groups433 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups434 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4106508, 0, 0, 0, 10734, 5367, 5367, 7135604, 1297383, 1297383, 103528, 113110, 1811864, 905932, 905932, 1157531, 578766, 578766, 1215200, 615644, 307822, 307822, 427182, 213591, 213591]

theorem sharpenedSourceRow434 :
    checkLocalSharpenedRow sharpenedStoredWitness 434 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 434
    (by decide) groups434 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups435 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3941987, 0, 0, 0, 9892, 4946, 4946, 6855777, 1246505, 1246505, 99634, 108478, 1740810, 870405, 870405, 1113964, 556982, 556982, 1167546, 592413, 296207, 296207, 410430, 205215, 205215]

theorem sharpenedSourceRow435 :
    checkLocalSharpenedRow sharpenedStoredWitness 435 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 435
    (by decide) groups435 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups436 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3790144, 0, 0, 0, 9146, 4573, 4573, 6597068, 1199467, 1199467, 96022, 104211, 1675119, 837560, 837560, 1073557, 536779, 536779, 1123487, 570870, 285435, 285435, 394942, 197471, 197471]

theorem sharpenedSourceRow436 :
    checkLocalSharpenedRow sharpenedStoredWitness 436 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 436
    (by decide) groups436 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups437 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3649570, 0, 0, 0, 8481, 4241, 4241, 6357175, 1155850, 1155850, 92663, 100267, 1614206, 807103, 807103, 1035979, 517990, 517990, 1082633, 550840, 275420, 275420, 380580, 190290, 190290]

theorem sharpenedSourceRow437 :
    checkLocalSharpenedRow sharpenedStoredWitness 437 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 437
    (by decide) groups437 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups438 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3519053, 0, 0, 0, 7886, 3943, 3943, 6134116, 1115294, 1115294, 89531, 96610, 1557567, 778784, 778784, 1000942, 500471, 500471, 1044646, 532167, 266084, 266084, 367227, 183614, 183614]

theorem sharpenedSourceRow438 :
    checkLocalSharpenedRow sharpenedStoredWitness 438 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 438
    (by decide) groups438 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows430To438 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (430 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow430
  · exact sharpenedSourceRow431
  · exact sharpenedSourceRow432
  · exact sharpenedSourceRow433
  · exact sharpenedSourceRow434
  · exact sharpenedSourceRow435
  · exact sharpenedSourceRow436
  · exact sharpenedSourceRow437
  · exact sharpenedSourceRow438

#print axioms sharpenedSourceRows430To438

end PeriodicAcoustic.Class62
