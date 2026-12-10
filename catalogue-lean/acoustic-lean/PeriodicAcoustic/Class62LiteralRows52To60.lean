import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups52 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [18924972]

theorem sharpenedSourceRow52 :
    checkLocalSharpenedRow sharpenedStoredWitness 52 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 52
    (by decide) groups52 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups53 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [18119654]

theorem sharpenedSourceRow53 :
    checkLocalSharpenedRow sharpenedStoredWitness 53 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 53
    (by decide) groups53 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups54 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [17380076]

theorem sharpenedSourceRow54 :
    checkLocalSharpenedRow sharpenedStoredWitness 54 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 54
    (by decide) groups54 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups55 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [16698504]

theorem sharpenedSourceRow55 :
    checkLocalSharpenedRow sharpenedStoredWitness 55 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 55
    (by decide) groups55 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups56 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [16068372]

theorem sharpenedSourceRow56 :
    checkLocalSharpenedRow sharpenedStoredWitness 56 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 56
    (by decide) groups56 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups57 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [15484068]

theorem sharpenedSourceRow57 :
    checkLocalSharpenedRow sharpenedStoredWitness 57 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 57
    (by decide) groups57 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups58 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [14940767]

theorem sharpenedSourceRow58 :
    checkLocalSharpenedRow sharpenedStoredWitness 58 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 58
    (by decide) groups58 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups59 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [14434301]

theorem sharpenedSourceRow59 :
    checkLocalSharpenedRow sharpenedStoredWitness 59 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 59
    (by decide) groups59 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups60 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [13961045]

theorem sharpenedSourceRow60 :
    checkLocalSharpenedRow sharpenedStoredWitness 60 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 60
    (by decide) groups60 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows52To60 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (52 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow52
  · exact sharpenedSourceRow53
  · exact sharpenedSourceRow54
  · exact sharpenedSourceRow55
  · exact sharpenedSourceRow56
  · exact sharpenedSourceRow57
  · exact sharpenedSourceRow58
  · exact sharpenedSourceRow59
  · exact sharpenedSourceRow60

#print axioms sharpenedSourceRows52To60

end PeriodicAcoustic.Class62
