import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups380 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3279936, 0, 0, 0, 6869, 3435, 3435, 5926180, 1077488, 1077488, 93210, 86604, 1504768, 752384, 752384, 1040625, 520313, 520313, 1009234, 550840, 275420, 275420, 354778, 177389, 177389]

theorem sharpenedSourceRow380 :
    checkLocalSharpenedRow sharpenedStoredWitness 380 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 380
    (by decide) groups380 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups381 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3393029, 0, 0, 0, 7351, 3676, 3676, 6134116, 1115294, 1115294, 96610, 89531, 1557567, 778784, 778784, 1078547, 539274, 539274, 1044646, 570870, 285435, 285435, 367227, 183614, 183614]

theorem sharpenedSourceRow381 :
    checkLocalSharpenedRow sharpenedStoredWitness 381 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 381
    (by decide) groups381 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups382 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3514201, 0, 0, 0, 7886, 3943, 3943, 6357175, 1155850, 1155850, 100267, 92663, 1614206, 807103, 807103, 1119338, 559669, 559669, 1082633, 592413, 296207, 296207, 380580, 190290, 190290]

theorem sharpenedSourceRow382 :
    checkLocalSharpenedRow sharpenedStoredWitness 382 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 382
    (by decide) groups382 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups383 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3644351, 0, 0, 0, 8481, 4241, 4241, 6597068, 1199467, 1199467, 104211, 96022, 1675119, 837560, 837560, 1163336, 581668, 581668, 1123487, 615644, 307822, 307822, 394942, 197471, 197471]

theorem sharpenedSourceRow383 :
    checkLocalSharpenedRow sharpenedStoredWitness 383 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 383
    (by decide) groups383 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups384 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3784516, 0, 0, 0, 9146, 4573, 4573, 6855777, 1246505, 1246505, 108478, 99634, 1740810, 870405, 870405, 1210933, 605467, 605467, 1167546, 640773, 320387, 320387, 410430, 205215, 205215]

theorem sharpenedSourceRow384 :
    checkLocalSharpenedRow sharpenedStoredWitness 384 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 384
    (by decide) groups384 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups385 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [3935899, 0, 0, 0, 9892, 4946, 4946, 7135604, 1297383, 1297383, 113110, 103528, 1811864, 905932, 905932, 1262591, 631296, 631296, 1215200, 668040, 334020, 334020, 427182, 213591, 213591]

theorem sharpenedSourceRow385 :
    checkLocalSharpenedRow sharpenedStoredWitness 385 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 385
    (by decide) groups385 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups386 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4099903, 0, 0, 0, 10734, 5367, 5367, 7439247, 1352591, 1352591, 118155, 107738, 1888964, 944482, 944482, 1318853, 659427, 659427, 1266911, 697730, 348865, 348865, 445360, 222680, 222680]

theorem sharpenedSourceRow386 :
    checkLocalSharpenedRow sharpenedStoredWitness 386 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 386
    (by decide) groups386 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups387 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4278175, 0, 0, 0, 11688, 5844, 5844, 7769880, 1412706, 1412706, 123671, 112306, 1972918, 986459, 986459, 1380361, 690181, 690181, 1323218, 730183, 365092, 365092, 465154, 232577, 232577]

theorem sharpenedSourceRow387 :
    checkLocalSharpenedRow sharpenedStoredWitness 387 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 387
    (by decide) groups387 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups388 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4472664, 0, 0, 0, 12775, 6388, 6388, 8131270, 1478413, 1478413, 129727, 117277, 2064682, 1032341, 1032341, 1447887, 723944, 723944, 1384763, 765801, 382901, 382901, 486789, 243395, 243395]

theorem sharpenedSourceRow388 :
    checkLocalSharpenedRow sharpenedStoredWitness 388 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 388
    (by decide) groups388 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups389 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨6, by decide⟩).zip
    [4685689, 0, 0, 0, 14022, 7011, 7011, 8527917, 1550531, 1550531, 136407, 122710, 2165398, 1082699, 1082699, 1522358, 761179, 761179, 1452313, 805073, 402537, 402537, 510534, 255267, 255267]

theorem sharpenedSourceRow389 :
    checkLocalSharpenedRow sharpenedStoredWitness 389 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 389
    (by decide) groups389 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows380To389 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (380 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow380
  · exact sharpenedSourceRow381
  · exact sharpenedSourceRow382
  · exact sharpenedSourceRow383
  · exact sharpenedSourceRow384
  · exact sharpenedSourceRow385
  · exact sharpenedSourceRow386
  · exact sharpenedSourceRow387
  · exact sharpenedSourceRow388
  · exact sharpenedSourceRow389

#print axioms sharpenedSourceRows380To389

end PeriodicAcoustic.Class62
