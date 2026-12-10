import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow42 :
    checkLocalSharpenedRow sharpenedStoredWitness 42 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 42
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow43 :
    checkLocalSharpenedRow sharpenedStoredWitness 43 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 43
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow44 :
    checkLocalSharpenedRow sharpenedStoredWitness 44 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 44
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow45 :
    checkLocalSharpenedRow sharpenedStoredWitness 45 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 45
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow46 :
    checkLocalSharpenedRow sharpenedStoredWitness 46 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 46
    (by decide) (by decide) (by decide +kernel)

private def groups47 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [24332106]

theorem sharpenedSourceRow47 :
    checkLocalSharpenedRow sharpenedStoredWitness 47 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 47
    (by decide) groups47 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups48 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [23016857]

theorem sharpenedSourceRow48 :
    checkLocalSharpenedRow sharpenedStoredWitness 48 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 48
    (by decide) groups48 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups49 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [21836506]

theorem sharpenedSourceRow49 :
    checkLocalSharpenedRow sharpenedStoredWitness 49 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 49
    (by decide) groups49 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups50 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [20771310]

theorem sharpenedSourceRow50 :
    checkLocalSharpenedRow sharpenedStoredWitness 50 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 50
    (by decide) groups50 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups51 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨0, by decide⟩).zip
    [19805203]

theorem sharpenedSourceRow51 :
    checkLocalSharpenedRow sharpenedStoredWitness 51 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 51
    (by decide) groups51 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows42To51 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (42 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow42
  · exact sharpenedSourceRow43
  · exact sharpenedSourceRow44
  · exact sharpenedSourceRow45
  · exact sharpenedSourceRow46
  · exact sharpenedSourceRow47
  · exact sharpenedSourceRow48
  · exact sharpenedSourceRow49
  · exact sharpenedSourceRow50
  · exact sharpenedSourceRow51

#print axioms sharpenedSourceRows42To51

end PeriodicAcoustic.Class62
