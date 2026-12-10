import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow357 :
    checkLocalSharpenedRow sharpenedStoredWitness 357 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 357
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow358 :
    checkLocalSharpenedRow sharpenedStoredWitness 358 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 358
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow359 :
    checkLocalSharpenedRow sharpenedStoredWitness 359 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 359
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow360 :
    checkLocalSharpenedRow sharpenedStoredWitness 360 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 360
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow361 :
    checkLocalSharpenedRow sharpenedStoredWitness 361 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 361
    (by decide) (by decide) (by decide +kernel)

private def groups362 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 77700, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow362 :
    checkLocalSharpenedRow sharpenedStoredWitness 362 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 362
    (by decide) groups362 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups363 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 45880, 0, 0, 0, 0, 353137, 176569, 176569, 0, 3128160, 2536609, 1268305, 1268305, 1804906, 902453, 902453, 50754859, 9228157, 9228157, 765623, 707700, 5837881, 2918941, 2918941, 3891921, 1945961, 1945961, 24332106]

theorem sharpenedSourceRow363 :
    checkLocalSharpenedRow sharpenedStoredWitness 363 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 363
    (by decide) groups363 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows357To363 (j : Fin 7) :
    checkLocalSharpenedRow sharpenedStoredWitness (357 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow357
  · exact sharpenedSourceRow358
  · exact sharpenedSourceRow359
  · exact sharpenedSourceRow360
  · exact sharpenedSourceRow361
  · exact sharpenedSourceRow362
  · exact sharpenedSourceRow363

#print axioms sharpenedSourceRows357To363

end PeriodicAcoustic.Class62
