import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups178 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2546177, 41312094, 7511290, 7511290, 600396, 653984, 730183, 1574985, 365092, 787493, 365092, 787493, 486789, 1012110, 243395, 506055, 243395, 506055, 4480526]

theorem sharpenedSourceRow178 :
    checkLocalSharpenedRow sharpenedStoredWitness 178 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 178
    (by decide) groups178 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups179 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2433014, 39476001, 7177455, 7177455, 574750, 623672, 697730, 1504986, 348865, 752493, 348865, 752493, 465154, 968666, 232577, 484333, 232577, 484333, 4285368]

theorem sharpenedSourceRow179 :
    checkLocalSharpenedRow sharpenedStoredWitness 179 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 179
    (by decide) groups179 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups180 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2329481, 37796172, 6872032, 6872032, 551206, 596045, 668040, 1440944, 334020, 720472, 334020, 720472, 445360, 928800, 222680, 464400, 222680, 464400, 4106508]

theorem sharpenedSourceRow180 :
    checkLocalSharpenedRow sharpenedStoredWitness 180 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 180
    (by decide) groups180 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups181 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2234400, 36253471, 6591541, 6591541, 529515, 570763, 640773, 1382130, 320387, 691065, 320387, 691065, 427182, 892086, 213591, 446043, 213591, 446043, 3941987]

theorem sharpenedSourceRow181 :
    checkLocalSharpenedRow sharpenedStoredWitness 181 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 181
    (by decide) groups181 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups182 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2146777, 34831766, 6333049, 6333049, 509467, 547538, 615644, 1327928, 307822, 663964, 307822, 663964, 410430, 858166, 205215, 429083, 205215, 429083, 3790144]

theorem sharpenedSourceRow182 :
    checkLocalSharpenedRow sharpenedStoredWitness 182 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 182
    (by decide) groups182 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups183 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2065767, 33517360, 6094066, 6094066, 490882, 526130, 592413, 1277818, 296207, 638909, 296207, 638909, 394942, 826730, 197471, 413365, 197471, 413365, 3649570]

theorem sharpenedSourceRow183 :
    checkLocalSharpenedRow sharpenedStoredWitness 183 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 183
    (by decide) groups183 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups184 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [1990648, 32298547, 5872463, 5872463, 473605, 506333, 570870, 1231352, 285435, 615676, 285435, 615676, 380580, 797517, 190290, 398759, 190290, 398759, 3519053]

theorem sharpenedSourceRow184 :
    checkLocalSharpenedRow sharpenedStoredWitness 184 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 184
    (by decide) groups184 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups185 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [1920800, 31165264, 5666412, 5666412, 457503, 487971, 550840, 1188147, 275420, 594074, 275420, 594074, 367227, 770299, 183614, 385150, 183614, 385150, 3397552]

theorem sharpenedSourceRow185 :
    checkLocalSharpenedRow sharpenedStoredWitness 185 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 185
    (by decide) groups185 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups186 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [1855689, 30108815, 5474330, 5474330, 442460, 470895, 532167, 1147870, 266084, 573935, 266084, 573935, 354778, 744877, 177389, 372439, 177389, 372439, 3284163]

theorem sharpenedSourceRow186 :
    checkLocalSharpenedRow sharpenedStoredWitness 186 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 186
    (by decide) groups186 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows178To186 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (178 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow178
  · exact sharpenedSourceRow179
  · exact sharpenedSourceRow180
  · exact sharpenedSourceRow181
  · exact sharpenedSourceRow182
  · exact sharpenedSourceRow183
  · exact sharpenedSourceRow184
  · exact sharpenedSourceRow185
  · exact sharpenedSourceRow186

#print axioms sharpenedSourceRows178To186

end PeriodicAcoustic.Class62
