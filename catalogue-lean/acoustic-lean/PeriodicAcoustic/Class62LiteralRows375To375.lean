import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups375 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [1188147, 594074, 594074, 797517, 398759, 398759, 6134116, 1115294, 1115294, 93210, 92663, 0, 0, 0, 7351, 3676, 3676, 4408603, 811043, 1504768, 752384, 752384, 1000942, 500471, 500471, 30108815, 5474330, 5474330, 454974, 457503, 3463150, 1731575, 1731575, 2308767, 1154384, 1154384, 14434301]

theorem sharpenedSourceRow375 :
    checkLocalSharpenedRow sharpenedStoredWitness 375 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 375
    (by decide) groups375 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows375To375 (j : Fin 1) :
    checkLocalSharpenedRow sharpenedStoredWitness (375 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow375

#print axioms sharpenedSourceRows375To375

end PeriodicAcoustic.Class62
