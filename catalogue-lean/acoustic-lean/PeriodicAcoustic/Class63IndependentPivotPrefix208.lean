import PeriodicAcoustic.Class63PivotCorrectionsPreserve208

/-! Consecutive pivots whose earlier crossing entries are zero may all be
checked against columns of the same initial state. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

structure RecordedPivot208 where
  column : ℕ → DyadicComplexRect
  pivot : DyadicInterval
  activeRows : List ℕ
  corrections : Cached208Entries

def applyRecordedPivots208 (S : LowerTriangle) (series : List RecordedPivot208) : LowerTriangle :=
  series.foldl (fun T w => applyRecordedPivotCorrections208 T w.corrections) S

theorem replayFrom208_of_independentRecordedPivots {n k fuel : ℕ} {S : LowerTriangle}
    (series : List RecordedPivot208) (hLen : k+series.length+fuel ≤ n)
    (hColumns : ∀ j : Fin series.length, ∀ i, k+j.val ≤ i → i < n →
      lookup S i (k+j.val) = series[j.val].column i)
    (hSupport : ∀ j : Fin series.length, ∀ i, k+j.val < i → i < n →
      (i ∈ series[j.val].activeRows ↔ series[j.val].column i ≠ zeroRect))
    (hCheck : ∀ j : Fin series.length,
      checkRecordedPivotCorrections208 n (k+j.val) series[j.val].column series[j.val].pivot
        series[j.val].activeRows series[j.val].corrections = true)
    (hNoCross : ∀ u v : Fin series.length, u < v → series[u.val].column (k+v.val) = zeroRect) :
    replayFrom208 n k (series.length+fuel) S =
      (replayFrom208 n (k+series.length) fuel (applyRecordedPivots208 S series)).map
        ((series.map RecordedPivot208.pivot) ++ ·) := by
  induction series generalizing k S with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.add_zero,applyRecordedPivots208,List.foldl_nil,List.map_nil,
      List.nil_append]
    cases replayFrom208 n k fuel S <;> rfl
  | cons first rest ih =>
    let head : Fin (first::rest).length := ⟨0,by simp⟩
    let next := applyRecordedPivotCorrections208 S first.corrections
    have hHeadColumn (i : ℕ) (hki : k ≤ i) (hi : i < n) :
        lookup S i k = first.column i := by
      simpa only [head,Nat.add_zero,List.getElem_cons_zero] using
        hColumns head i (by simpa only [head,Nat.add_zero] using hki) hi
    have hHeadSupport (i : ℕ) (hki : k < i) (hi : i < n) :
        i ∈ first.activeRows ↔ first.column i ≠ zeroRect := by
      simpa only [head,Nat.add_zero,List.getElem_cons_zero] using
        hSupport head i (by simpa only [head,Nat.add_zero] using hki) hi
    have hHeadCheck :
        checkRecordedPivotCorrections208 n k first.column first.pivot first.activeRows first.corrections = true := by
      simpa only [head,Nat.add_zero,List.getElem_cons_zero] using hCheck head
    have hIndex (j : Fin rest.length) : k+(j.val+1) = (k+1)+j.val := by omega
    have hNextColumns (j : Fin rest.length) (i : ℕ) (hki : (k+1)+j.val ≤ i) (hi : i < n) :
        lookup next i ((k+1)+j.val) = rest[j.val].column i := by
      have hCross : first.column ((k+1)+j.val) = zeroRect := by
        simpa only [head,List.getElem_cons_zero,Fin.val_succ,hIndex j] using
          hNoCross head j.succ (by simp [head])
      have hPreserve : lookup next i ((k+1)+j.val) = lookup S i ((k+1)+j.val) :=
        checkRecordedPivotCorrections_preserves_zero_crossing_column hHeadCheck hHeadSupport
          S i _ (by omega) (lt_of_le_of_lt hki hi) hCross
      have hInitial : lookup S i ((k+1)+j.val) = rest[j.val].column i := by
        simpa only [hIndex j,Fin.val_succ,List.getElem_cons_succ] using
          hColumns j.succ i (by simpa only [Fin.val_succ,hIndex j] using hki) hi
      exact hPreserve.trans hInitial
    have hNextSupport (j : Fin rest.length) (i : ℕ) (hki : (k+1)+j.val < i) (hi : i < n) :
        i ∈ rest[j.val].activeRows ↔ rest[j.val].column i ≠ zeroRect := by
      simpa only [hIndex j,Fin.val_succ,List.getElem_cons_succ] using
        hSupport j.succ i (by simpa only [Fin.val_succ,hIndex j] using hki) hi
    have hNextCheck (j : Fin rest.length) :
        checkRecordedPivotCorrections208 n ((k+1)+j.val) rest[j.val].column rest[j.val].pivot
          rest[j.val].activeRows rest[j.val].corrections = true := by
      simpa only [hIndex j,Fin.val_succ,List.getElem_cons_succ] using hCheck j.succ
    have hNextNoCross (u v : Fin rest.length) (h : u < v) :
        rest[u.val].column ((k+1)+v.val) = zeroRect := by
      simpa only [hIndex v,Fin.val_succ,List.getElem_cons_succ] using hNoCross u.succ v.succ (by simpa using h)
    have hNextLen : k+1+rest.length+fuel ≤ n := by
      simp only [List.length_cons] at hLen
      omega
    have hStep := replayFrom208_of_checkRecordedPivotCorrections (fuel := rest.length+fuel)
      (by omega : k+1+(rest.length+fuel) ≤ n) hHeadColumn hHeadSupport hHeadCheck
    have hTail := ih (k := k+1) (S := next) hNextLen hNextColumns hNextSupport hNextCheck hNextNoCross
    have hFuel : (first::rest).length+fuel = (rest.length+fuel)+1 := by
      simp only [List.length_cons]
      omega
    have hPosition : k+(first::rest).length = (k+1)+rest.length := by
      simp only [List.length_cons]
      omega
    rw [hFuel,hStep]
    change (replayFrom208 n (k+1) (rest.length+fuel) next).map (first.pivot :: ·) = _
    rw [hTail,hPosition]
    change ((replayFrom208 n (k+1+rest.length) fuel (applyRecordedPivots208 next rest)).map
      ((rest.map RecordedPivot208.pivot) ++ ·)).map (first.pivot :: ·) =
        (replayFrom208 n (k+1+rest.length) fuel (applyRecordedPivots208 next rest)).map
          (((first::rest).map RecordedPivot208.pivot) ++ ·)
    cases replayFrom208 n (k+1+rest.length) fuel (applyRecordedPivots208 next rest) <;> rfl

end PeriodicAcoustic.Class63.Dyadic208
