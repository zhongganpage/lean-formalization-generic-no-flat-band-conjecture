import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def groups453 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [4929548, 1736522, 868261, 868261, 1111844, 555922, 555922, 45549232, 8281679, 8281679, 724402, 659227, 805073, 402537, 402537, 536716, 268358, 268358, 2807324]

theorem sharpenedSourceRow453 :
    checkLocalSharpenedRow sharpenedStoredWitness 453 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 453
    (by decide) groups453 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups454 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [5189613, 1830388, 915194, 915194, 1169468, 584734, 584734, 48011353, 8729337, 8729337, 765623, 693190, 848591, 424296, 424296, 565727, 282864, 282864, 2959071]

theorem sharpenedSourceRow454 :
    checkLocalSharpenedRow sharpenedStoredWitness 454 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 454
    (by decide) groups454 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups455 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [5478669, 1934981, 967491, 967491, 1233395, 616698, 616698, 50754859, 9228157, 9228157, 77700, 730844, 897082, 448541, 448541, 598055, 299028, 299028, 3128160]

theorem sharpenedSourceRow455 :
    checkLocalSharpenedRow sharpenedStoredWitness 455 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 455
    (by decide) groups455 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups456 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [2713899, 0, 0, 0, 1065754, 532877, 532877, 0, 0, 0, 0, 707700, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow456 :
    checkLocalSharpenedRow sharpenedStoredWitness 456 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 456
    (by decide) groups456 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRow457 :
    checkLocalSharpenedRow sharpenedStoredWitness 457 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 457
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow458 :
    checkLocalSharpenedRow sharpenedStoredWitness 458 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 458
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow459 :
    checkLocalSharpenedRow sharpenedStoredWitness 459 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 459
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow460 :
    checkLocalSharpenedRow sharpenedStoredWitness 460 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 460
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow461 :
    checkLocalSharpenedRow sharpenedStoredWitness 461 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 461
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow462 :
    checkLocalSharpenedRow sharpenedStoredWitness 462 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 462
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRows453To462 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (453 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow453
  · exact sharpenedSourceRow454
  · exact sharpenedSourceRow455
  · exact sharpenedSourceRow456
  · exact sharpenedSourceRow457
  · exact sharpenedSourceRow458
  · exact sharpenedSourceRow459
  · exact sharpenedSourceRow460
  · exact sharpenedSourceRow461
  · exact sharpenedSourceRow462

#print axioms sharpenedSourceRows453To462

end PeriodicAcoustic.Class62
