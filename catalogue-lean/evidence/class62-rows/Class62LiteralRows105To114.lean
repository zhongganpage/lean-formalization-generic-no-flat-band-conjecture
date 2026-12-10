import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow105 :
    checkLocalSharpenedRow sharpenedStoredWitness 105 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 105
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow106 :
    checkLocalSharpenedRow sharpenedStoredWitness 106 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 106
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow107 :
    checkLocalSharpenedRow sharpenedStoredWitness 107 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 107
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow108 :
    checkLocalSharpenedRow sharpenedStoredWitness 108 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 108
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow109 :
    checkLocalSharpenedRow sharpenedStoredWitness 109 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 109
    (by decide) (by decide) (by decide +kernel)

private def groups110 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [0, 0, 0, 3891921, 1945961, 1945961, 7179725]

theorem sharpenedSourceRow110 :
    checkLocalSharpenedRow sharpenedStoredWitness 110 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 110
    (by decide) groups110 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups111 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [5837881, 2918941, 2918941, 3681547, 1840774, 1840774, 6791631]

theorem sharpenedSourceRow111 :
    checkLocalSharpenedRow sharpenedStoredWitness 111 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 111
    (by decide) groups111 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups112 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [5522320, 2761160, 2761160, 3492750, 1746375, 1746375, 6443343]

theorem sharpenedSourceRow112 :
    checkLocalSharpenedRow sharpenedStoredWitness 112 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 112
    (by decide) groups112 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups113 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [5239124, 2619562, 2619562, 3322372, 1661186, 1661186, 6129033]

theorem sharpenedSourceRow113 :
    checkLocalSharpenedRow sharpenedStoredWitness 113 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 113
    (by decide) groups113 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups114 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [4983557, 2491779, 2491779, 3167843, 1583922, 1583922, 5843962]

theorem sharpenedSourceRow114 :
    checkLocalSharpenedRow sharpenedStoredWitness 114 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 114
    (by decide) groups114 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows105To114 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (105 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow105
  · exact sharpenedSourceRow106
  · exact sharpenedSourceRow107
  · exact sharpenedSourceRow108
  · exact sharpenedSourceRow109
  · exact sharpenedSourceRow110
  · exact sharpenedSourceRow111
  · exact sharpenedSourceRow112
  · exact sharpenedSourceRow113
  · exact sharpenedSourceRow114

#print axioms sharpenedSourceRows105To114

end PeriodicAcoustic.Class62
