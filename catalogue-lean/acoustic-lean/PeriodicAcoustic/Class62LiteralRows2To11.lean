import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups2 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [15484068]

theorem sharpenedSourceRow2 :
    checkLocalSharpenedRow sharpenedStoredWitness 2 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 2
    (by decide) groups2 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups3 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [16068372]

theorem sharpenedSourceRow3 :
    checkLocalSharpenedRow sharpenedStoredWitness 3 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 3
    (by decide) groups3 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups4 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [16698504]

theorem sharpenedSourceRow4 :
    checkLocalSharpenedRow sharpenedStoredWitness 4 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 4
    (by decide) groups4 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups5 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [17380076]

theorem sharpenedSourceRow5 :
    checkLocalSharpenedRow sharpenedStoredWitness 5 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 5
    (by decide) groups5 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups6 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [18119654]

theorem sharpenedSourceRow6 :
    checkLocalSharpenedRow sharpenedStoredWitness 6 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 6
    (by decide) groups6 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups7 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [18924972]

theorem sharpenedSourceRow7 :
    checkLocalSharpenedRow sharpenedStoredWitness 7 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 7
    (by decide) groups7 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups8 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [19805203]

theorem sharpenedSourceRow8 :
    checkLocalSharpenedRow sharpenedStoredWitness 8 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 8
    (by decide) groups8 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups9 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [20771310]

theorem sharpenedSourceRow9 :
    checkLocalSharpenedRow sharpenedStoredWitness 9 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 9
    (by decide) groups9 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups10 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [21836506]

theorem sharpenedSourceRow10 :
    checkLocalSharpenedRow sharpenedStoredWitness 10 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 10
    (by decide) groups10 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups11 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [23016857]

theorem sharpenedSourceRow11 :
    checkLocalSharpenedRow sharpenedStoredWitness 11 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 11
    (by decide) groups11 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows2To11 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (2 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow2
  · exact sharpenedSourceRow3
  · exact sharpenedSourceRow4
  · exact sharpenedSourceRow5
  · exact sharpenedSourceRow6
  · exact sharpenedSourceRow7
  · exact sharpenedSourceRow8
  · exact sharpenedSourceRow9
  · exact sharpenedSourceRow10
  · exact sharpenedSourceRow11

#print axioms sharpenedSourceRows2To11

end PeriodicAcoustic.Class62
