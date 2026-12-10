import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups569 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [13961045]

theorem sharpenedSourceRow569 :
    checkLocalSharpenedRow sharpenedStoredWitness 569 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 569
    (by decide) groups569 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups570 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [14434301]

theorem sharpenedSourceRow570 :
    checkLocalSharpenedRow sharpenedStoredWitness 570 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 570
    (by decide) groups570 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups571 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [14940767]

theorem sharpenedSourceRow571 :
    checkLocalSharpenedRow sharpenedStoredWitness 571 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 571
    (by decide) groups571 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups572 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [15484068]

theorem sharpenedSourceRow572 :
    checkLocalSharpenedRow sharpenedStoredWitness 572 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 572
    (by decide) groups572 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups573 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [16068372]

theorem sharpenedSourceRow573 :
    checkLocalSharpenedRow sharpenedStoredWitness 573 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 573
    (by decide) groups573 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups574 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [16698504]

theorem sharpenedSourceRow574 :
    checkLocalSharpenedRow sharpenedStoredWitness 574 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 574
    (by decide) groups574 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups575 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [17380076]

theorem sharpenedSourceRow575 :
    checkLocalSharpenedRow sharpenedStoredWitness 575 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 575
    (by decide) groups575 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups576 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [18119654]

theorem sharpenedSourceRow576 :
    checkLocalSharpenedRow sharpenedStoredWitness 576 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 576
    (by decide) groups576 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups577 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [18924972]

theorem sharpenedSourceRow577 :
    checkLocalSharpenedRow sharpenedStoredWitness 577 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 577
    (by decide) groups577 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups578 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [19805203]

theorem sharpenedSourceRow578 :
    checkLocalSharpenedRow sharpenedStoredWitness 578 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 578
    (by decide) groups578 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows569To578 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (569 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow569
  · exact sharpenedSourceRow570
  · exact sharpenedSourceRow571
  · exact sharpenedSourceRow572
  · exact sharpenedSourceRow573
  · exact sharpenedSourceRow574
  · exact sharpenedSourceRow575
  · exact sharpenedSourceRow576
  · exact sharpenedSourceRow577
  · exact sharpenedSourceRow578

#print axioms sharpenedSourceRows569To578

end PeriodicAcoustic.Class62
