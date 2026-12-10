import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups241 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [765801, 382901, 382901, 486789, 243395, 243395, 2064682, 1032341, 1032341, 1447887, 723944, 723944, 1384763, 8131270, 1478413, 1478413, 117277, 129727, 0, 0, 0, 12775, 6388, 6388, 4472664]

theorem sharpenedSourceRow241 :
    checkLocalSharpenedRow sharpenedStoredWitness 241 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 241
    (by decide) groups241 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups242 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [730183, 365092, 365092, 465154, 232577, 232577, 1972918, 986459, 986459, 1380361, 690181, 690181, 1323218, 7769880, 1412706, 1412706, 112306, 123671, 0, 0, 0, 11688, 5844, 5844, 4278175]

theorem sharpenedSourceRow242 :
    checkLocalSharpenedRow sharpenedStoredWitness 242 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 242
    (by decide) groups242 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups243 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [697730, 348865, 348865, 445360, 222680, 222680, 1888964, 944482, 944482, 1318853, 659427, 659427, 1266911, 7439247, 1352591, 1352591, 107738, 118155, 0, 0, 0, 10734, 5367, 5367, 4099903]

theorem sharpenedSourceRow243 :
    checkLocalSharpenedRow sharpenedStoredWitness 243 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 243
    (by decide) groups243 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups244 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [668040, 334020, 334020, 427182, 213591, 213591, 1811864, 905932, 905932, 1262591, 631296, 631296, 1215200, 7135604, 1297383, 1297383, 103528, 113110, 0, 0, 0, 9892, 4946, 4946, 3935899]

theorem sharpenedSourceRow244 :
    checkLocalSharpenedRow sharpenedStoredWitness 244 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 244
    (by decide) groups244 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups245 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [640773, 320387, 320387, 410430, 205215, 205215, 1740810, 870405, 870405, 1210933, 605467, 605467, 1167546, 6855777, 1246505, 1246505, 99634, 108478, 0, 0, 0, 9146, 4573, 4573, 3784516]

theorem sharpenedSourceRow245 :
    checkLocalSharpenedRow sharpenedStoredWitness 245 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 245
    (by decide) groups245 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups246 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [615644, 307822, 307822, 394942, 197471, 197471, 1675119, 837560, 837560, 1163336, 581668, 581668, 1123487, 6597068, 1199467, 1199467, 96022, 104211, 0, 0, 0, 8481, 4241, 4241, 3644351]

theorem sharpenedSourceRow246 :
    checkLocalSharpenedRow sharpenedStoredWitness 246 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 246
    (by decide) groups246 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups247 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [592413, 296207, 296207, 380580, 190290, 190290, 1614206, 807103, 807103, 1119338, 559669, 559669, 1082633, 6357175, 1155850, 1155850, 92663, 100267, 0, 0, 0, 7886, 3943, 3943, 3514201]

theorem sharpenedSourceRow247 :
    checkLocalSharpenedRow sharpenedStoredWitness 247 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 247
    (by decide) groups247 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups248 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [570870, 285435, 285435, 367227, 183614, 183614, 1557567, 778784, 778784, 1078547, 539274, 539274, 1044646, 6134116, 1115294, 1115294, 89531, 96610, 0, 0, 0, 7351, 3676, 3676, 3393029]

theorem sharpenedSourceRow248 :
    checkLocalSharpenedRow sharpenedStoredWitness 248 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 248
    (by decide) groups248 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups249 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [550840, 275420, 275420, 354778, 177389, 177389, 1504768, 752384, 752384, 1040625, 520313, 520313, 1009234, 5926180, 1077488, 1077488, 86604, 93210, 0, 0, 0, 6869, 3435, 3435, 3279936]

theorem sharpenedSourceRow249 :
    checkLocalSharpenedRow sharpenedStoredWitness 249 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 249
    (by decide) groups249 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows241To249 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (241 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow241
  · exact sharpenedSourceRow242
  · exact sharpenedSourceRow243
  · exact sharpenedSourceRow244
  · exact sharpenedSourceRow245
  · exact sharpenedSourceRow246
  · exact sharpenedSourceRow247
  · exact sharpenedSourceRow248
  · exact sharpenedSourceRow249

#print axioms sharpenedSourceRows241To249

end PeriodicAcoustic.Class62
