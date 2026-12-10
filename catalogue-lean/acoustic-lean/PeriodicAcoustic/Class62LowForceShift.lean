import PeriodicAcoustic.Class62LowPlacementAction
import PeriodicAcoustic.Class62SharpenedSupport

/-! Replace repeated low force magnitude calculations by the stored
finite axial data at the zero vertical layer. -/

namespace PeriodicAcoustic.Class62

def shiftLowForceData (r : ℤ) (a : DetuningRow × ℕ) : DetuningRow × ℕ :=
  ((a.1.1,r+a.1.2),a.2)

theorem forceInput_shiftZero (p : DetuningRow) (k : ForceOffset) :
    forceInput p k = (shiftLowForceData p.2 (forceInput (p.1,0) k,0)).1 := by
  obtain ⟨n,r⟩ := p
  exact Prod.ext rfl (by dsimp [forceInput,shiftLowForceData]; omega)

theorem localForceData_shiftZero (n r : ℤ)
    (hR : ∀ k : ForceOffset, sharpenedGrid.contains (forceInput (n,r) k) = true)
    (h0 : ∀ k : ForceOffset, sharpenedGrid.contains (forceInput (n,0) k) = true) :
    localForceData sharpenedGrid (n,r) =
      (localForceData sharpenedGrid (n,0)).map (shiftLowForceData r) := by
  unfold localForceData
  rw [List.map_flatMap]
  apply congrArg (List.flatMap · (List.finRange 5))
  funext a
  rw [List.map_filterMap]
  apply congrArg (List.filterMap · (List.finRange 3))
  funext b
  simp only [hR,h0,Bool.and_true]
  have hGrid : forceInputGrid (n,r) (a,b) = forceInputGrid (n,0) (a,b) := rfl
  rw [hGrid]
  by_cases h : forceInputGrid (n,0) (a,b) = 0
  · simp [h]
  · simp only [h,ne_eq,not_false_eq_true,decide_true,ite_true,Option.map_some]
    rw [forceInput_shiftZero]
    rfl

end PeriodicAcoustic.Class62

