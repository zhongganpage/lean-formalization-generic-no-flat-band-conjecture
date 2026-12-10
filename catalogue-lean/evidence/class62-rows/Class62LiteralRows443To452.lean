import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups443 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3284163, 1147870, 573935, 573935, 744877, 372439, 372439, 30108815, 5474330, 5474330, 470895, 442460, 532167, 266084, 266084, 354778, 177389, 177389, 1855689]

theorem sharpenedSourceRow443 :
    checkLocalSharpenedRow sharpenedStoredWitness 443 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 443
    (by decide) groups443 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups444 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3397552, 1188147, 594074, 594074, 770299, 385150, 385150, 31165264, 5666412, 5666412, 487971, 457503, 550840, 275420, 275420, 367227, 183614, 183614, 1920800]

theorem sharpenedSourceRow444 :
    checkLocalSharpenedRow sharpenedStoredWitness 444 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 444
    (by decide) groups444 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups445 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3519053, 1231352, 615676, 615676, 797517, 398759, 398759, 32298547, 5872463, 5872463, 506333, 473605, 570870, 285435, 285435, 380580, 190290, 190290, 1990648]

theorem sharpenedSourceRow445 :
    checkLocalSharpenedRow sharpenedStoredWitness 445 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 445
    (by decide) groups445 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups446 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3649570, 1277818, 638909, 638909, 826730, 413365, 413365, 33517360, 6094066, 6094066, 526130, 490882, 592413, 296207, 296207, 394942, 197471, 197471, 2065767]

theorem sharpenedSourceRow446 :
    checkLocalSharpenedRow sharpenedStoredWitness 446 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 446
    (by decide) groups446 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups447 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3790144, 1327928, 663964, 663964, 858166, 429083, 429083, 34831766, 6333049, 6333049, 547538, 509467, 615644, 307822, 307822, 410430, 205215, 205215, 2146777]

theorem sharpenedSourceRow447 :
    checkLocalSharpenedRow sharpenedStoredWitness 447 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 447
    (by decide) groups447 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups448 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3941987, 1382130, 691065, 691065, 892086, 446043, 446043, 36253471, 6591541, 6591541, 570763, 529515, 640773, 320387, 320387, 427182, 213591, 213591, 2234400]

theorem sharpenedSourceRow448 :
    checkLocalSharpenedRow sharpenedStoredWitness 448 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 448
    (by decide) groups448 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups449 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4106508, 1440944, 720472, 720472, 928800, 464400, 464400, 37796172, 6872032, 6872032, 596045, 551206, 668040, 334020, 334020, 445360, 222680, 222680, 2329481]

theorem sharpenedSourceRow449 :
    checkLocalSharpenedRow sharpenedStoredWitness 449 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 449
    (by decide) groups449 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups450 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4285368, 1504986, 752493, 752493, 968666, 484333, 484333, 39476001, 7177455, 7177455, 623672, 574750, 697730, 348865, 348865, 465154, 232577, 232577, 2433014]

theorem sharpenedSourceRow450 :
    checkLocalSharpenedRow sharpenedStoredWitness 450 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 450
    (by decide) groups450 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups451 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4480526, 1574985, 787493, 787493, 1012110, 506055, 506055, 41312094, 7511290, 7511290, 653984, 600396, 730183, 365092, 365092, 486789, 243395, 243395, 2546177]

theorem sharpenedSourceRow451 :
    checkLocalSharpenedRow sharpenedStoredWitness 451 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 451
    (by decide) groups451 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups452 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4694318, 1651813, 825907, 825907, 1059634, 529817, 529817, 43327319, 7877695, 7877695, 687394, 628437, 765801, 382901, 382901, 510534, 255267, 255267, 2670381]

theorem sharpenedSourceRow452 :
    checkLocalSharpenedRow sharpenedStoredWitness 452 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 452
    (by decide) groups452 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows443To452 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (443 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow443
  · exact sharpenedSourceRow444
  · exact sharpenedSourceRow445
  · exact sharpenedSourceRow446
  · exact sharpenedSourceRow447
  · exact sharpenedSourceRow448
  · exact sharpenedSourceRow449
  · exact sharpenedSourceRow450
  · exact sharpenedSourceRow451
  · exact sharpenedSourceRow452

#print axioms sharpenedSourceRows443To452

end PeriodicAcoustic.Class62
