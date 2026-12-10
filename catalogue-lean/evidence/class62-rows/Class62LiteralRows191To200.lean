import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups191 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [532167, 266084, 266084, 367227, 183614, 183614, 1557567, 778784, 778784, 1000942, 500471, 500471, 1044646, 6134116, 1115294, 1115294, 96610, 89531, 0, 0, 0, 7886, 3943, 3943, 3519053]

theorem sharpenedSourceRow191 :
    checkLocalSharpenedRow sharpenedStoredWitness 191 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 191
    (by decide) groups191 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups192 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [550840, 275420, 275420, 380580, 190290, 190290, 1614206, 807103, 807103, 1035979, 517990, 517990, 1082633, 6357175, 1155850, 1155850, 100267, 92663, 0, 0, 0, 8481, 4241, 4241, 3649570]

theorem sharpenedSourceRow192 :
    checkLocalSharpenedRow sharpenedStoredWitness 192 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 192
    (by decide) groups192 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups193 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [570870, 285435, 285435, 394942, 197471, 197471, 1675119, 837560, 837560, 1073557, 536779, 536779, 1123487, 6597068, 1199467, 1199467, 104211, 96022, 0, 0, 0, 9146, 4573, 4573, 3790144]

theorem sharpenedSourceRow193 :
    checkLocalSharpenedRow sharpenedStoredWitness 193 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 193
    (by decide) groups193 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups194 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [592413, 296207, 296207, 410430, 205215, 205215, 1740810, 870405, 870405, 1113964, 556982, 556982, 1167546, 6855777, 1246505, 1246505, 108478, 99634, 0, 0, 0, 9892, 4946, 4946, 3941987]

theorem sharpenedSourceRow194 :
    checkLocalSharpenedRow sharpenedStoredWitness 194 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 194
    (by decide) groups194 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups195 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [615644, 307822, 307822, 427182, 213591, 213591, 1811864, 905932, 905932, 1157531, 578766, 578766, 1215200, 7135604, 1297383, 1297383, 113110, 103528, 0, 0, 0, 10734, 5367, 5367, 4106508]

theorem sharpenedSourceRow195 :
    checkLocalSharpenedRow sharpenedStoredWitness 195 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 195
    (by decide) groups195 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups196 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [640773, 320387, 320387, 445360, 222680, 222680, 1888964, 944482, 944482, 1204644, 602322, 602322, 1266911, 7439247, 1352591, 1352591, 118155, 107738, 0, 0, 0, 11688, 5844, 5844, 4285368]

theorem sharpenedSourceRow196 :
    checkLocalSharpenedRow sharpenedStoredWitness 196 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 196
    (by decide) groups196 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups197 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [668040, 334020, 334020, 465154, 232577, 232577, 1972918, 986459, 986459, 1255754, 627877, 627877, 1323218, 7769880, 1412706, 1412706, 123671, 112306, 0, 0, 0, 12775, 6388, 6388, 4480526]

theorem sharpenedSourceRow197 :
    checkLocalSharpenedRow sharpenedStoredWitness 197 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 197
    (by decide) groups197 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups198 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [697730, 348865, 348865, 486789, 243395, 243395, 2064682, 1032341, 1032341, 1311394, 655697, 655697, 1384763, 8131270, 1478413, 1478413, 129727, 117277, 0, 0, 0, 14022, 7011, 7011, 4694318]

theorem sharpenedSourceRow198 :
    checkLocalSharpenedRow sharpenedStoredWitness 198 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 198
    (by decide) groups198 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups199 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [730183, 365092, 365092, 510534, 255267, 255267, 2165398, 1082699, 1082699, 1372191, 686096, 686096, 1452313, 8527917, 1550531, 1550531, 136407, 122710, 0, 0, 0, 15460, 7730, 7730, 4929548]

theorem sharpenedSourceRow199 :
    checkLocalSharpenedRow sharpenedStoredWitness 199 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 199
    (by decide) groups199 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups200 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨3, by decide⟩).zip
    [765801, 382901, 382901, 536716, 268358, 268358, 2276444, 1138222, 1138222, 1438898, 719449, 719449, 1526790, 8965246, 1630045, 1630045, 143812, 128670, 0, 0, 0, 17131, 8566, 8566, 5189613]

theorem sharpenedSourceRow200 :
    checkLocalSharpenedRow sharpenedStoredWitness 200 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 200
    (by decide) groups200 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows191To200 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (191 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow191
  · exact sharpenedSourceRow192
  · exact sharpenedSourceRow193
  · exact sharpenedSourceRow194
  · exact sharpenedSourceRow195
  · exact sharpenedSourceRow196
  · exact sharpenedSourceRow197
  · exact sharpenedSourceRow198
  · exact sharpenedSourceRow199
  · exact sharpenedSourceRow200

#print axioms sharpenedSourceRows191To200

end PeriodicAcoustic.Class62
