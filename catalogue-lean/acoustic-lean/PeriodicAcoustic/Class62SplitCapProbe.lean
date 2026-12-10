import PeriodicAcoustic.Class62SplitCapChecker

namespace PeriodicAcoustic.Class62

private def row364Caps : List ℕ := [1934981,967491,967491,1065754,532877,532877,9989846,1816336,1816336,152067,169880,0,0,0,19089,9545,9545,7179725,1257791,2399495,1199748,1199748,1593862,796931,796931,48011353,8729337,8729337,724402,730844,5522320,2761160,2761160,3681547,1840774,1840774,23016857]

private def row364Groups : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨5,by decide⟩).zip row364Caps

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem sharpenedStoredWitness_splitSquareCaps_row364 :
    checkLocalSharpenedRow sharpenedStoredWitness 364 = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps 364 (by decide) row364Groups ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem sharpenedStoredWitness_splitLow_row346 :
    checkLocalSharpenedRow sharpenedStoredWitness 346 = true :=
  checkLocalSharpenedRow_of_innerLowResponse 346
    (by decide) (by decide) (by decide +kernel)

#print axioms sharpenedStoredWitness_splitSquareCaps_row364
#print axioms sharpenedStoredWitness_splitLow_row346

end PeriodicAcoustic.Class62

