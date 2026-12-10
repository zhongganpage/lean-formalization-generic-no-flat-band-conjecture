import PeriodicAcoustic.Class49AxialJacobi
import PeriodicAcoustic.Class61CachedEndpointReplay
import PeriodicAcoustic.Class63LiteralLowerSchur
import PeriodicAcoustic.Class65MiddleEndpointAssembly

/-! The three closed ranges in the original benchmark overlap in
physical units. Only the named finite comparison inputs remain. -/

noncomputable section

namespace PeriodicAcoustic.Class49

open Set

theorem noFlatOn_univ_of_literalWindowChecks
    (h58 : NoFlatOn tensor.field (Icc 0 (((2614 : ℝ)/100)*Real.pi^2)))
    (h61 : ∀ i : Fin 9, Class61.cachedEndpointAccepted (Class61.windowRow i) false = true ∧
      Class61.cachedEndpointAccepted (Class61.windowRow i) true = true)
    (h63 : ∀ i : Fin 7, Class63.cachedReplay208_checks i false = true)
    (h65 : Class65.MiddleInertiaRowsExclude) :
    NoFlatOn tensor.field univ := by
  have hLow := Class61.noFlatOn_Class61_of_cachedReplay h58 h61
  have hMiddle := Class63.noFlatOn_middle_of_cachedLowerReplay208 h63
  have hHigh := Class65.noFlatOn_middle_and_high_of_inertia_rows h65
  have hOverlap :
      Class56.physicalScale*(718/100) ≤ ((2943 : ℝ)/100)*Real.pi^2 := by
    unfold Class56.physicalScale
    nlinarith only [sq_nonneg Real.pi]
  intro E _
  by_cases hE : E < 0
  · exact Jacobi.noFlat_low_6699 E (hE.trans_le (by positivity))
  · by_cases hL : E ≤ ((2943 : ℝ)/100)*Real.pi^2
    · exact hLow E ⟨le_of_not_gt hE,hL⟩
    · by_cases hM : E ≤ Class56.physicalScale*(1238/100)
      · exact hMiddle E ⟨hOverlap.trans (le_of_not_ge hL),hM⟩
      · exact hHigh E (le_of_not_ge hM)

end PeriodicAcoustic.Class49
