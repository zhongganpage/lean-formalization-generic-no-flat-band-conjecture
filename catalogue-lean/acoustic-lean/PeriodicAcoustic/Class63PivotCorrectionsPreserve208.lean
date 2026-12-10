import PeriodicAcoustic.Class63RecordedPivotCorrections208

/-! An update leaves future pivot columns unchanged when their indices
are outside the certified pivot support. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

theorem lookup_applyRecordedPivotCorrections208_of_key_absent (S : LowerTriangle)
    (C : Cached208Entries) (i j : ℕ) (h : (i,j) ∉ C.map Prod.fst) :
    lookup (applyRecordedPivotCorrections208 S C) i j = lookup S i j := by
  unfold applyRecordedPivotCorrections208 lookup
  apply Std.HashMap.getD_insertMany_list_of_contains_eq_false
  rw [List.map_map]
  change (C.map Prod.fst).contains (i,j) = false
  exact Bool.eq_false_iff.mpr fun hm => h (List.contains_iff_mem.mp hm)

theorem checkRecordedPivotCorrections_preserves_column {n k : ℕ} {col : ℕ → DyadicComplexRect}
    {p : DyadicInterval} {rows : List ℕ} {C : Cached208Entries}
    (hCheck : checkRecordedPivotCorrections208 n k col p rows C = true)
    (S : LowerTriangle) (i j : ℕ) (h : j ∉ rows) :
    lookup (applyRecordedPivotCorrections208 S C) i j = lookup S i j := by
  have hKeys : C.map Prod.fst = pivotCorrectionKeys208 n k rows := by
    simp only [checkRecordedPivotCorrections208,Bool.and_eq_true,decide_eq_true_eq] at hCheck
    exact hCheck.2.1
  apply lookup_applyRecordedPivotCorrections208_of_key_absent
  rw [hKeys]
  exact fun hMem => h (mem_pivotCorrectionKeys208.mp hMem).2.1

theorem checkRecordedPivotCorrections_preserves_zero_crossing_column
    {n k : ℕ} {col : ℕ → DyadicComplexRect} {p : DyadicInterval}
    {rows : List ℕ} {C : Cached208Entries}
    (hCheck : checkRecordedPivotCorrections208 n k col p rows C = true)
    (hSupport : ∀ j, k < j → j < n → (j ∈ rows ↔ col j ≠ zeroRect))
    (S : LowerTriangle) (i j : ℕ) (hkj : k < j) (hj : j < n) (hCross : col j = zeroRect) :
    lookup (applyRecordedPivotCorrections208 S C) i j = lookup S i j := by
  apply checkRecordedPivotCorrections_preserves_column hCheck S i j
  exact fun hjRows => (hSupport j hkj hj).mp hjRows hCross

end PeriodicAcoustic.Class63.Dyadic208
