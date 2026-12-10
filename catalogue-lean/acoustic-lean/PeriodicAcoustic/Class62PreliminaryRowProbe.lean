import PeriodicAcoustic.Class62PreliminaryLocalRows

/-! Representative ordinary-kernel checks on the exact preliminary
vector, including the highest observed weighted response. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem preliminaryCachedRowResponse2_exact :
    preliminaryCachedRowResponse 2 = 1443430200000000 := by
  decide +kernel

theorem preliminaryLocalRowBound2 : preliminaryLocalRowBound 2 := by
  apply preliminaryLocalRowBound_of_cached
  rw [preliminaryCachedRowResponse2_exact]
  decide +kernel

#print axioms preliminaryLocalRowBound2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem preliminaryCachedRowResponse51_exact :
    preliminaryCachedRowResponse 51 = 7145099500821821 := by
  decide +kernel

theorem preliminaryLocalRowBound51 : preliminaryLocalRowBound 51 := by
  apply preliminaryLocalRowBound_of_cached
  rw [preliminaryCachedRowResponse51_exact]
  decide +kernel

#print axioms preliminaryLocalRowBound51

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem preliminaryCachedRowResponse153_exact :
    preliminaryCachedRowResponse 153 = 1323452881565 := by
  decide +kernel

theorem preliminaryLocalRowBound153 : preliminaryLocalRowBound 153 := by
  apply preliminaryLocalRowBound_of_cached
  rw [preliminaryCachedRowResponse153_exact]
  decide +kernel

#print axioms preliminaryLocalRowBound153

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem preliminaryCachedRowResponse368_exact :
    preliminaryCachedRowResponse 368 = 2476000962076160 := by
  decide +kernel

theorem preliminaryLocalRowBound368 : preliminaryLocalRowBound 368 := by
  apply preliminaryLocalRowBound_of_cached
  rw [preliminaryCachedRowResponse368_exact]
  decide +kernel

#print axioms preliminaryLocalRowBound368

end PeriodicAcoustic.Class62
