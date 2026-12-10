import PeriodicAcoustic.Class52IntervalKernelChunks
import PeriodicAcoustic.Class52IntervalPanelLookup

/-! An independently checked initial row can be reused alongside lesser
chunks of the subsequent LDL replay. -/

namespace PeriodicAcoustic.Class52.IntervalReplay.Kernel

/-- The row condition checks the actual rounded entries through the
diagonal, including zero entries absent from the sparse cache. -/
def checkPanelCacheRow (r : WindowRow) (wholeOnly : Bool) (R : CachedRows) (i : ℕ) : Bool :=
  let S := restoreRows R
  (List.range (i+1)).all fun j =>
    decide (lookup S i j = encloseGaussian (panelEntry r wholeOnly i j))

theorem lookup_of_checkPanelCacheRow {r : WindowRow} {wholeOnly : Bool} {R : CachedRows}
    {i j : ℕ} (hji : j ≤ i) (hCheck : checkPanelCacheRow r wholeOnly R i = true) :
    lookup (restoreRows R) i j = encloseGaussian (panelEntry r wholeOnly i j) := by
  unfold checkPanelCacheRow at hCheck
  have hJ := (List.all_eq_true.mp hCheck) j (List.mem_range.mpr (Nat.lt_succ_of_le hji))
  exact of_decide_eq_true hJ

/-- Every checked initial cache row can be replaced by its literal
finite list before rechecking elimination chunks. -/
theorem replay_eq_of_checkPanelCacheRows {r : WindowRow} {wholeOnly : Bool}
    {R : CachedRows} {n : ℕ} (hSize : n = r.indices.card)
    (hCheck : ∀ i < n, checkPanelCacheRow r wholeOnly R i = true) :
    replay n (restoreRows R) = IntervalReplay.replayPanel r wholeOnly := by
  change replay n (restoreRows R) =
    IntervalReplay.replay r.indices.card (panelInitialTriangle r wholeOnly)
  rw [← hSize]
  apply replay_eq
  intro i j _ hji hi
  rw [lookup_of_checkPanelCacheRow hji (hCheck i hi),
    panelInitialTriangle_lookup_eq_enclose r wholeOnly hji (hSize ▸ hi)]

end PeriodicAcoustic.Class52.IntervalReplay.Kernel
