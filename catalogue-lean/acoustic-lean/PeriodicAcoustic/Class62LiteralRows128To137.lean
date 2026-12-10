import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups128 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [1920800, 31165264, 5666412, 5666412, 487971, 457503, 550840, 1188147, 275420, 594074, 275420, 594074, 367227, 815505, 183614, 407753, 183614, 407753, 3514201]

theorem sharpenedSourceRow128 :
    checkLocalSharpenedRow sharpenedStoredWitness 128 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 128
    (by decide) groups128 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups129 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [1990648, 32298547, 5872463, 5872463, 506333, 473605, 570870, 1231352, 285435, 615676, 285435, 615676, 380580, 846076, 190290, 423038, 190290, 423038, 3644351]

theorem sharpenedSourceRow129 :
    checkLocalSharpenedRow sharpenedStoredWitness 129 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 129
    (by decide) groups129 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups130 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2065767, 33517360, 6094066, 6094066, 526130, 490882, 592413, 1277818, 296207, 638909, 296207, 638909, 394942, 879028, 197471, 439514, 197471, 439514, 3784516]

theorem sharpenedSourceRow130 :
    checkLocalSharpenedRow sharpenedStoredWitness 130 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 130
    (by decide) groups130 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups131 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2146777, 34831766, 6333049, 6333049, 547538, 509467, 615644, 1327928, 307822, 663964, 307822, 663964, 410430, 914652, 205215, 457326, 205215, 457326, 3935899]

theorem sharpenedSourceRow131 :
    checkLocalSharpenedRow sharpenedStoredWitness 131 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 131
    (by decide) groups131 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups132 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2234400, 36253471, 6591541, 6591541, 570763, 529515, 640773, 1382130, 320387, 691065, 320387, 691065, 427182, 953286, 213591, 476643, 213591, 476643, 4099903]

theorem sharpenedSourceRow132 :
    checkLocalSharpenedRow sharpenedStoredWitness 132 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 132
    (by decide) groups132 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups133 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2329481, 37796172, 6872032, 6872032, 596045, 551206, 668040, 1440944, 334020, 720472, 334020, 720472, 445360, 995329, 222680, 497665, 222680, 497665, 4278175]

theorem sharpenedSourceRow133 :
    checkLocalSharpenedRow sharpenedStoredWitness 133 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 133
    (by decide) groups133 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups134 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2433014, 39476001, 7177455, 7177455, 623672, 574750, 697730, 1504986, 348865, 752493, 348865, 752493, 465154, 1041253, 232577, 520627, 232577, 520627, 4472664]

theorem sharpenedSourceRow134 :
    checkLocalSharpenedRow sharpenedStoredWitness 134 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 134
    (by decide) groups134 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups135 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2546177, 41312094, 7511290, 7511290, 653984, 600396, 730183, 1574985, 365092, 787493, 365092, 787493, 486789, 1091620, 243395, 545810, 243395, 545810, 4685689]

theorem sharpenedSourceRow135 :
    checkLocalSharpenedRow sharpenedStoredWitness 135 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 135
    (by decide) groups135 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups136 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2670381, 43327319, 7877695, 7877695, 687394, 628437, 765801, 1651813, 382901, 825907, 382901, 825907, 510534, 1147111, 255267, 573556, 255267, 573556, 4920034]

theorem sharpenedSourceRow136 :
    checkLocalSharpenedRow sharpenedStoredWitness 136 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 136
    (by decide) groups136 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups137 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2807324, 45549232, 8281679, 8281679, 724402, 659227, 805073, 1736522, 402537, 868261, 402537, 868261, 536716, 1208547, 268358, 604274, 268358, 604274, 5179071]

theorem sharpenedSourceRow137 :
    checkLocalSharpenedRow sharpenedStoredWitness 137 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 137
    (by decide) groups137 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows128To137 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (128 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow128
  · exact sharpenedSourceRow129
  · exact sharpenedSourceRow130
  · exact sharpenedSourceRow131
  · exact sharpenedSourceRow132
  · exact sharpenedSourceRow133
  · exact sharpenedSourceRow134
  · exact sharpenedSourceRow135
  · exact sharpenedSourceRow136
  · exact sharpenedSourceRow137

#print axioms sharpenedSourceRows128To137

end PeriodicAcoustic.Class62
