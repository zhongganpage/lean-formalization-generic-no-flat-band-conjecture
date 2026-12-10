import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow168 :
    checkLocalSharpenedRow sharpenedStoredWitness 168 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 168
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow169 :
    checkLocalSharpenedRow sharpenedStoredWitness 169 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 169
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow170 :
    checkLocalSharpenedRow sharpenedStoredWitness 170 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 170
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow171 :
    checkLocalSharpenedRow sharpenedStoredWitness 171 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 171
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow172 :
    checkLocalSharpenedRow sharpenedStoredWitness 172 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 172
    (by decide) (by decide) (by decide +kernel)

private def groups173 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [0, 0, 0, 0, 707700, 0, 0, 0, 0, 0, 0, 0, 0, 1065754, 0, 532877, 0, 532877, 2713899]

theorem sharpenedSourceRow173 :
    checkLocalSharpenedRow sharpenedStoredWitness 173 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 173
    (by decide) groups173 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups174 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [3128160, 50754859, 9228157, 9228157, 730844, 77700, 897082, 1934981, 448541, 967491, 448541, 967491, 598055, 1233395, 299028, 616698, 299028, 616698, 5478669]

theorem sharpenedSourceRow174 :
    checkLocalSharpenedRow sharpenedStoredWitness 174 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 174
    (by decide) groups174 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups175 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2959071, 48011353, 8729337, 8729337, 693190, 765623, 848591, 1830388, 424296, 915194, 424296, 915194, 565727, 1169468, 282864, 584734, 282864, 584734, 5189613]

theorem sharpenedSourceRow175 :
    checkLocalSharpenedRow sharpenedStoredWitness 175 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 175
    (by decide) groups175 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups176 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2807324, 45549232, 8281679, 8281679, 659227, 724402, 805073, 1736522, 402537, 868261, 402537, 868261, 536716, 1111844, 268358, 555922, 268358, 555922, 4929548]

theorem sharpenedSourceRow176 :
    checkLocalSharpenedRow sharpenedStoredWitness 176 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 176
    (by decide) groups176 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups177 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2670381, 43327319, 7877695, 7877695, 628437, 687394, 765801, 1651813, 382901, 825907, 382901, 825907, 510534, 1059634, 255267, 529817, 255267, 529817, 4694318]

theorem sharpenedSourceRow177 :
    checkLocalSharpenedRow sharpenedStoredWitness 177 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 177
    (by decide) groups177 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows168To177 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (168 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow168
  · exact sharpenedSourceRow169
  · exact sharpenedSourceRow170
  · exact sharpenedSourceRow171
  · exact sharpenedSourceRow172
  · exact sharpenedSourceRow173
  · exact sharpenedSourceRow174
  · exact sharpenedSourceRow175
  · exact sharpenedSourceRow176
  · exact sharpenedSourceRow177

#print axioms sharpenedSourceRows168To177

end PeriodicAcoustic.Class62
