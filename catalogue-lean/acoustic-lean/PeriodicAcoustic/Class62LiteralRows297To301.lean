import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow297 :
    checkLocalSharpenedRow sharpenedStoredWitness 297 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 297
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow298 :
    checkLocalSharpenedRow sharpenedStoredWitness 298 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 298
    (by decide) (by decide) (by decide +kernel)

private def groups299 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45880, 0, 0, 0, 0, 310800, 155400, 155400, 0]

theorem sharpenedSourceRow299 :
    checkLocalSharpenedRow sharpenedStoredWitness 299 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 299
    (by decide) groups299 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups300 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [0, 0, 0, 77700, 0, 0, 0, 0, 0, 0, 0, 0, 183520, 0, 91760, 0, 91760, 0, 1701280, 0, 0, 0, 353137, 176569, 176569, 9989846, 1816336, 1816336, 152067, 169880, 1934981, 967491, 967491, 1276940, 638470, 638470, 7179725]

theorem sharpenedSourceRow300 :
    checkLocalSharpenedRow sharpenedStoredWitness 300 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 300
    (by decide) groups300 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups301 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨4, by decide⟩).zip
    [50754859, 9228157, 9228157, 765623, 707700, 5837881, 2536609, 2918941, 1268305, 2918941, 1268305, 3891921, 1696914, 1945961, 848457, 1945961, 848457, 24332106, 1518842, 0, 0, 0, 19089, 9545, 9545, 9449854, 1718156, 1718156, 143812, 142514, 1830388, 915194, 915194, 1208547, 604274, 604274, 6791631]

theorem sharpenedSourceRow301 :
    checkLocalSharpenedRow sharpenedStoredWitness 301 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 301
    (by decide) groups301 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows297To301 (j : Fin 5) :
    checkLocalSharpenedRow sharpenedStoredWitness (297 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow297
  · exact sharpenedSourceRow298
  · exact sharpenedSourceRow299
  · exact sharpenedSourceRow300
  · exact sharpenedSourceRow301

#print axioms sharpenedSourceRows297To301

end PeriodicAcoustic.Class62
