import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups619 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [21836506]

theorem sharpenedSourceRow619 :
    checkLocalSharpenedRow sharpenedStoredWitness 619 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 619
    (by decide) groups619 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups620 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [20771310]

theorem sharpenedSourceRow620 :
    checkLocalSharpenedRow sharpenedStoredWitness 620 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 620
    (by decide) groups620 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups621 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [19805203]

theorem sharpenedSourceRow621 :
    checkLocalSharpenedRow sharpenedStoredWitness 621 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 621
    (by decide) groups621 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups622 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [18924972]

theorem sharpenedSourceRow622 :
    checkLocalSharpenedRow sharpenedStoredWitness 622 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 622
    (by decide) groups622 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups623 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [18119654]

theorem sharpenedSourceRow623 :
    checkLocalSharpenedRow sharpenedStoredWitness 623 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 623
    (by decide) groups623 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups624 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [17380076]

theorem sharpenedSourceRow624 :
    checkLocalSharpenedRow sharpenedStoredWitness 624 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 624
    (by decide) groups624 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups625 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [16698504]

theorem sharpenedSourceRow625 :
    checkLocalSharpenedRow sharpenedStoredWitness 625 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 625
    (by decide) groups625 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups626 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [16068372]

theorem sharpenedSourceRow626 :
    checkLocalSharpenedRow sharpenedStoredWitness 626 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 626
    (by decide) groups626 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups627 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [15484068]

theorem sharpenedSourceRow627 :
    checkLocalSharpenedRow sharpenedStoredWitness 627 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 627
    (by decide) groups627 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows619To627 (j : Fin 9) :
    checkLocalSharpenedRow sharpenedStoredWitness (619 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow619
  · exact sharpenedSourceRow620
  · exact sharpenedSourceRow621
  · exact sharpenedSourceRow622
  · exact sharpenedSourceRow623
  · exact sharpenedSourceRow624
  · exact sharpenedSourceRow625
  · exact sharpenedSourceRow626
  · exact sharpenedSourceRow627

#print axioms sharpenedSourceRows619To627

end PeriodicAcoustic.Class62
