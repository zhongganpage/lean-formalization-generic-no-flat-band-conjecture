import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups516 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [6129033, 5239124, 2619562, 2619562, 3322372, 1661186, 1661186]

theorem sharpenedSourceRow516 :
    checkLocalSharpenedRow sharpenedStoredWitness 516 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 516
    (by decide) groups516 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups517 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [6443343, 5522320, 2761160, 2761160, 3492750, 1746375, 1746375]

theorem sharpenedSourceRow517 :
    checkLocalSharpenedRow sharpenedStoredWitness 517 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 517
    (by decide) groups517 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups518 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [6791631, 5837881, 2918941, 2918941, 3681547, 1840774, 1840774]

theorem sharpenedSourceRow518 :
    checkLocalSharpenedRow sharpenedStoredWitness 518 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 518
    (by decide) groups518 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups519 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨8, by decide⟩).zip
    [7179725, 0, 0, 0, 3891921, 1945961, 1945961]

theorem sharpenedSourceRow519 :
    checkLocalSharpenedRow sharpenedStoredWitness 519 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 519
    (by decide) groups519 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow520 :
    checkLocalSharpenedRow sharpenedStoredWitness 520 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 520
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow521 :
    checkLocalSharpenedRow sharpenedStoredWitness 521 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 521
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow522 :
    checkLocalSharpenedRow sharpenedStoredWitness 522 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 522
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow523 :
    checkLocalSharpenedRow sharpenedStoredWitness 523 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 523
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow524 :
    checkLocalSharpenedRow sharpenedStoredWitness 524 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 524
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow525 :
    checkLocalSharpenedRow sharpenedStoredWitness 525 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 525
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows516To525 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (516 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow516
  · exact sharpenedSourceRow517
  · exact sharpenedSourceRow518
  · exact sharpenedSourceRow519
  · exact sharpenedSourceRow520
  · exact sharpenedSourceRow521
  · exact sharpenedSourceRow522
  · exact sharpenedSourceRow523
  · exact sharpenedSourceRow524
  · exact sharpenedSourceRow525

#print axioms sharpenedSourceRows516To525

end PeriodicAcoustic.Class62
