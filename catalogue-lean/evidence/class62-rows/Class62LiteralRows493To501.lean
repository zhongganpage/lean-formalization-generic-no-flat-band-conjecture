import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups493 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4920034, 1651813, 825907, 825907, 1147111, 573556, 573556, 43327319, 7877695, 7877695, 628437, 687394, 765801, 382901, 382901, 510534, 255267, 255267, 2670381]

theorem sharpenedSourceRow493 :
    checkLocalSharpenedRow sharpenedStoredWitness 493 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 493
    (by decide) groups493 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups494 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4685689, 1574985, 787493, 787493, 1091620, 545810, 545810, 41312094, 7511290, 7511290, 600396, 653984, 730183, 365092, 365092, 486789, 243395, 243395, 2546177]

theorem sharpenedSourceRow494 :
    checkLocalSharpenedRow sharpenedStoredWitness 494 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 494
    (by decide) groups494 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups495 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4472664, 1504986, 752493, 752493, 1041253, 520627, 520627, 39476001, 7177455, 7177455, 574750, 623672, 697730, 348865, 348865, 465154, 232577, 232577, 2433014]

theorem sharpenedSourceRow495 :
    checkLocalSharpenedRow sharpenedStoredWitness 495 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 495
    (by decide) groups495 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups496 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4278175, 1440944, 720472, 720472, 995329, 497665, 497665, 37796172, 6872032, 6872032, 551206, 596045, 668040, 334020, 334020, 445360, 222680, 222680, 2329481]

theorem sharpenedSourceRow496 :
    checkLocalSharpenedRow sharpenedStoredWitness 496 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 496
    (by decide) groups496 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups497 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4099903, 1382130, 691065, 691065, 953286, 476643, 476643, 36253471, 6591541, 6591541, 529515, 570763, 640773, 320387, 320387, 427182, 213591, 213591, 2234400]

theorem sharpenedSourceRow497 :
    checkLocalSharpenedRow sharpenedStoredWitness 497 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 497
    (by decide) groups497 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups498 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3935899, 1327928, 663964, 663964, 914652, 457326, 457326, 34831766, 6333049, 6333049, 509467, 547538, 615644, 307822, 307822, 410430, 205215, 205215, 2146777]

theorem sharpenedSourceRow498 :
    checkLocalSharpenedRow sharpenedStoredWitness 498 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 498
    (by decide) groups498 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups499 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3784516, 1277818, 638909, 638909, 879028, 439514, 439514, 33517360, 6094066, 6094066, 490882, 526130, 592413, 296207, 296207, 394942, 197471, 197471, 2065767]

theorem sharpenedSourceRow499 :
    checkLocalSharpenedRow sharpenedStoredWitness 499 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 499
    (by decide) groups499 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups500 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3644351, 1231352, 615676, 615676, 846076, 423038, 423038, 32298547, 5872463, 5872463, 473605, 506333, 570870, 285435, 285435, 380580, 190290, 190290, 1990648]

theorem sharpenedSourceRow500 :
    checkLocalSharpenedRow sharpenedStoredWitness 500 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 500
    (by decide) groups500 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups501 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [3514201, 1188147, 594074, 594074, 815505, 407753, 407753, 31165264, 5666412, 5666412, 457503, 487971, 550840, 275420, 275420, 367227, 183614, 183614, 1920800]

theorem sharpenedSourceRow501 :
    checkLocalSharpenedRow sharpenedStoredWitness 501 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 501
    (by decide) groups501 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows493To501 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (493 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow493
  · exact sharpenedSourceRow494
  · exact sharpenedSourceRow495
  · exact sharpenedSourceRow496
  · exact sharpenedSourceRow497
  · exact sharpenedSourceRow498
  · exact sharpenedSourceRow499
  · exact sharpenedSourceRow500
  · exact sharpenedSourceRow501

#print axioms sharpenedSourceRows493To501

end PeriodicAcoustic.Class62
