import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups579 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [20771310]

theorem sharpenedSourceRow579 :
    checkLocalSharpenedRow sharpenedStoredWitness 579 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 579
    (by decide) groups579 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups580 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [21836506]

theorem sharpenedSourceRow580 :
    checkLocalSharpenedRow sharpenedStoredWitness 580 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 580
    (by decide) groups580 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups581 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [23016857]

theorem sharpenedSourceRow581 :
    checkLocalSharpenedRow sharpenedStoredWitness 581 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 581
    (by decide) groups581 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups582 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨9, by decide⟩).zip
    [24332106]

theorem sharpenedSourceRow582 :
    checkLocalSharpenedRow sharpenedStoredWitness 582 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 582
    (by decide) groups582 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow583 :
    checkLocalSharpenedRow sharpenedStoredWitness 583 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 583
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow584 :
    checkLocalSharpenedRow sharpenedStoredWitness 584 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 584
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow585 :
    checkLocalSharpenedRow sharpenedStoredWitness 585 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 585
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow586 :
    checkLocalSharpenedRow sharpenedStoredWitness 586 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 586
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow587 :
    checkLocalSharpenedRow sharpenedStoredWitness 587 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 587
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow588 :
    checkLocalSharpenedRow sharpenedStoredWitness 588 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 588
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows579To588 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (579 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow579
  · exact sharpenedSourceRow580
  · exact sharpenedSourceRow581
  · exact sharpenedSourceRow582
  · exact sharpenedSourceRow583
  · exact sharpenedSourceRow584
  · exact sharpenedSourceRow585
  · exact sharpenedSourceRow586
  · exact sharpenedSourceRow587
  · exact sharpenedSourceRow588

#print axioms sharpenedSourceRows579To588

end PeriodicAcoustic.Class62
