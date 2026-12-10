import PeriodicAcoustic.Class62PreliminaryStoredWitness
import PeriodicAcoustic.Class62SharpenedStoredWitness

/-! Exact minima of the literal preliminary and sharpened witnesses,
in the same form as the executable replay. -/

namespace PeriodicAcoustic.Class62

theorem sharpenedStoredWitness_entry_lower (i : ℕ) (hi : i < sharpenedStoredWitness.size) :
    1685957 ≤ sharpenedStoredWitness[i] := by
  have h := sharpenedStoredWitness_weights_valid
  simp only [checkSharpenedWeights, Bool.and_eq_true] at h
  exact of_decide_eq_true ((Array.all_eq_true.mp h.2) i hi)

set_option maxRecDepth 15000 in
theorem sharpenedStoredWitness_minimum_attained :
    sharpenedStoredWitness.getD 168 0 = 1685957 ∧
      sharpenedStoredWitness.getD 461 0 = 1685957 := by
  decide +kernel

set_option maxRecDepth 15000 in
theorem sharpenedStoredWitness_foldl_minimum :
    sharpenedStoredWitness.foldl min sharpenedStoredWitness[0]! = 1685957 := by
  rw [← Array.foldl_toList]
  decide +kernel

set_option maxRecDepth 15000 in
theorem preliminaryStoredWitness_foldl_minimum :
    preliminaryStoredWitness.foldl min 1000000000 = 1680514 := by
  rw [← Array.foldl_toList]
  decide +kernel

#print axioms sharpenedStoredWitness_entry_lower
#print axioms sharpenedStoredWitness_minimum_attained
#print axioms sharpenedStoredWitness_foldl_minimum
#print axioms preliminaryStoredWitness_foldl_minimum

end PeriodicAcoustic.Class62
