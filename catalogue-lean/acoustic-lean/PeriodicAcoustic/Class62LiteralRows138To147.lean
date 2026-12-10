import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups138 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [2959071, 48011353, 8729337, 8729337, 765623, 693190, 848591, 1830388, 424296, 915194, 424296, 915194, 565727, 1276940, 282864, 638470, 282864, 638470, 5466922]

theorem sharpenedSourceRow138 :
    checkLocalSharpenedRow sharpenedStoredWitness 138 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 138
    (by decide) groups138 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups139 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [3128160, 50754859, 9228157, 9228157, 77700, 730844, 897082, 1934981, 448541, 967491, 448541, 967491, 598055, 310800, 299028, 155400, 299028, 155400, 2930465]

theorem sharpenedSourceRow139 :
    checkLocalSharpenedRow sharpenedStoredWitness 139 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 139
    (by decide) groups139 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups140 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [0, 0, 0, 0, 0, 707700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow140 :
    checkLocalSharpenedRow sharpenedStoredWitness 140 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 140
    (by decide) groups140 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups141 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨2, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow141 :
    checkLocalSharpenedRow sharpenedStoredWitness 141 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 141
    (by decide) groups141 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow142 :
    checkLocalSharpenedRow sharpenedStoredWitness 142 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 142
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow143 :
    checkLocalSharpenedRow sharpenedStoredWitness 143 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 143
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow144 :
    checkLocalSharpenedRow sharpenedStoredWitness 144 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 144
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow145 :
    checkLocalSharpenedRow sharpenedStoredWitness 145 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 145
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow146 :
    checkLocalSharpenedRow sharpenedStoredWitness 146 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 146
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow147 :
    checkLocalSharpenedRow sharpenedStoredWitness 147 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 147
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows138To147 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (138 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow138
  · exact sharpenedSourceRow139
  · exact sharpenedSourceRow140
  · exact sharpenedSourceRow141
  · exact sharpenedSourceRow142
  · exact sharpenedSourceRow143
  · exact sharpenedSourceRow144
  · exact sharpenedSourceRow145
  · exact sharpenedSourceRow146
  · exact sharpenedSourceRow147

#print axioms sharpenedSourceRows138To147

end PeriodicAcoustic.Class62
