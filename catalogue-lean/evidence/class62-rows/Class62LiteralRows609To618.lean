import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow609 :
    checkLocalSharpenedRow sharpenedStoredWitness 609 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 609
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow610 :
    checkLocalSharpenedRow sharpenedStoredWitness 610 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 610
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow611 :
    checkLocalSharpenedRow sharpenedStoredWitness 611 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 611
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow612 :
    checkLocalSharpenedRow sharpenedStoredWitness 612 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 612
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow613 :
    checkLocalSharpenedRow sharpenedStoredWitness 613 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 613
    (by decide) (by decide) (by decide +kernel)

private def groups614 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [0]

theorem sharpenedSourceRow614 :
    checkLocalSharpenedRow sharpenedStoredWitness 614 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 614
    (by decide) groups614 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups615 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [0]

theorem sharpenedSourceRow615 :
    checkLocalSharpenedRow sharpenedStoredWitness 615 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 615
    (by decide) groups615 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups616 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [0]

theorem sharpenedSourceRow616 :
    checkLocalSharpenedRow sharpenedStoredWitness 616 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 616
    (by decide) groups616 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups617 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [24332106]

theorem sharpenedSourceRow617 :
    checkLocalSharpenedRow sharpenedStoredWitness 617 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 617
    (by decide) groups617 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups618 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [23016857]

theorem sharpenedSourceRow618 :
    checkLocalSharpenedRow sharpenedStoredWitness 618 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 618
    (by decide) groups618 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows609To618 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (609 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow609
  · exact sharpenedSourceRow610
  · exact sharpenedSourceRow611
  · exact sharpenedSourceRow612
  · exact sharpenedSourceRow613
  · exact sharpenedSourceRow614
  · exact sharpenedSourceRow615
  · exact sharpenedSourceRow616
  · exact sharpenedSourceRow617
  · exact sharpenedSourceRow618

#print axioms sharpenedSourceRows609To618

end PeriodicAcoustic.Class62
