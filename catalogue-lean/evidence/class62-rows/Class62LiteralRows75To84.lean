import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups75 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [5522320, 2761160, 2761160, 3891921, 1945961, 1945961, 7179725]

theorem sharpenedSourceRow75 :
    checkLocalSharpenedRow sharpenedStoredWitness 75 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 75
    (by decide) groups75 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups76 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [5837881, 2918941, 2918941, 0, 0, 0, 0]

theorem sharpenedSourceRow76 :
    checkLocalSharpenedRow sharpenedStoredWitness 76 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 76
    (by decide) groups76 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups77 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow77 :
    checkLocalSharpenedRow sharpenedStoredWitness 77 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 77
    (by decide) groups77 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups78 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨1, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow78 :
    checkLocalSharpenedRow sharpenedStoredWitness 78 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 78
    (by decide) groups78 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow79 :
    checkLocalSharpenedRow sharpenedStoredWitness 79 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 79
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow80 :
    checkLocalSharpenedRow sharpenedStoredWitness 80 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 80
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow81 :
    checkLocalSharpenedRow sharpenedStoredWitness 81 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 81
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow82 :
    checkLocalSharpenedRow sharpenedStoredWitness 82 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 82
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow83 :
    checkLocalSharpenedRow sharpenedStoredWitness 83 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 83
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow84 :
    checkLocalSharpenedRow sharpenedStoredWitness 84 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 84
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows75To84 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (75 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow75
  · exact sharpenedSourceRow76
  · exact sharpenedSourceRow77
  · exact sharpenedSourceRow78
  · exact sharpenedSourceRow79
  · exact sharpenedSourceRow80
  · exact sharpenedSourceRow81
  · exact sharpenedSourceRow82
  · exact sharpenedSourceRow83
  · exact sharpenedSourceRow84

#print axioms sharpenedSourceRows75To84

end PeriodicAcoustic.Class62
