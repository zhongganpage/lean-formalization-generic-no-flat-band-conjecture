import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem sharpenedSourceRow483 :
    checkLocalSharpenedRow sharpenedStoredWitness 483 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 483
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow484 :
    checkLocalSharpenedRow sharpenedStoredWitness 484 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 484
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow485 :
    checkLocalSharpenedRow sharpenedStoredWitness 485 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 485
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow486 :
    checkLocalSharpenedRow sharpenedStoredWitness 486 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 486
    (by decide) (by decide) (by decide +kernel)

theorem sharpenedSourceRow487 :
    checkLocalSharpenedRow sharpenedStoredWitness 487 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 487
    (by decide) (by decide) (by decide +kernel)

private def groups488 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow488 :
    checkLocalSharpenedRow sharpenedStoredWitness 488 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 488
    (by decide) groups488 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups489 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 707700, 0, 0, 0, 0, 0, 0, 0, 0]

theorem sharpenedSourceRow489 :
    checkLocalSharpenedRow sharpenedStoredWitness 489 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 489
    (by decide) groups489 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups490 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [2930465, 1934981, 967491, 967491, 310800, 155400, 155400, 50754859, 9228157, 9228157, 730844, 77700, 897082, 448541, 448541, 598055, 299028, 299028, 3128160]

theorem sharpenedSourceRow490 :
    checkLocalSharpenedRow sharpenedStoredWitness 490 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 490
    (by decide) groups490 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups491 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [5466922, 1830388, 915194, 915194, 1276940, 638470, 638470, 48011353, 8729337, 8729337, 693190, 765623, 848591, 424296, 424296, 565727, 282864, 282864, 2959071]

theorem sharpenedSourceRow491 :
    checkLocalSharpenedRow sharpenedStoredWitness 491 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 491
    (by decide) groups491 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

private def groups492 : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨7, by decide⟩).zip
    [5179071, 1736522, 868261, 868261, 1208547, 604274, 604274, 45549232, 8281679, 8281679, 659227, 724402, 805073, 402537, 402537, 536716, 268358, 268358, 2807324]

theorem sharpenedSourceRow492 :
    checkLocalSharpenedRow sharpenedStoredWitness 492 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 492
    (by decide) groups492 ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

theorem sharpenedSourceRows483To492 (j : Fin 10) :
    checkLocalSharpenedRow sharpenedStoredWitness (483 + j.val) = true := by
  fin_cases j
  · exact sharpenedSourceRow483
  · exact sharpenedSourceRow484
  · exact sharpenedSourceRow485
  · exact sharpenedSourceRow486
  · exact sharpenedSourceRow487
  · exact sharpenedSourceRow488
  · exact sharpenedSourceRow489
  · exact sharpenedSourceRow490
  · exact sharpenedSourceRow491
  · exact sharpenedSourceRow492

#print axioms sharpenedSourceRows483To492

end PeriodicAcoustic.Class62
