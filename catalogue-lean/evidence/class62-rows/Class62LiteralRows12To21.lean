import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups12 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [24332106]

theorem sharpenedSourceRow12 :
    checkLocalSharpenedRow sharpenedStoredWitness 12 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 12
    (by decide) groups12 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups13 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [0]

theorem sharpenedSourceRow13 :
    checkLocalSharpenedRow sharpenedStoredWitness 13 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 13
    (by decide) groups13 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups14 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [0]

theorem sharpenedSourceRow14 :
    checkLocalSharpenedRow sharpenedStoredWitness 14 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 14
    (by decide) groups14 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups15 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [0]

theorem sharpenedSourceRow15 :
    checkLocalSharpenedRow sharpenedStoredWitness 15 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 15
    (by decide) groups15 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow16 :
    checkLocalSharpenedRow sharpenedStoredWitness 16 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 16
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow17 :
    checkLocalSharpenedRow sharpenedStoredWitness 17 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 17
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow18 :
    checkLocalSharpenedRow sharpenedStoredWitness 18 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 18
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow19 :
    checkLocalSharpenedRow sharpenedStoredWitness 19 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 19
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow20 :
    checkLocalSharpenedRow sharpenedStoredWitness 20 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 20
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow21 :
    checkLocalSharpenedRow sharpenedStoredWitness 21 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 21
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows12To21 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (12 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow12
  · exact sharpenedSourceRow13
  · exact sharpenedSourceRow14
  · exact sharpenedSourceRow15
  · exact sharpenedSourceRow16
  · exact sharpenedSourceRow17
  · exact sharpenedSourceRow18
  · exact sharpenedSourceRow19
  · exact sharpenedSourceRow20
  · exact sharpenedSourceRow21

#print axioms sharpenedSourceRows12To21

end PeriodicAcoustic.Class62
