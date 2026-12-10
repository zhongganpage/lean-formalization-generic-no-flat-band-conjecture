import PeriodicAcoustic.Class63PanelOneActualSecondPivotReplay
import PeriodicAcoustic.Class63PanelOneEarlyPivot2
import PeriodicAcoustic.Class63PanelOneEarlyPivot3
import PeriodicAcoustic.Class63PanelOneEarlyPivot4
import PeriodicAcoustic.Class63PanelOneEarlyPivot5
import PeriodicAcoustic.Class63PanelOneEarlyPivot6
import PeriodicAcoustic.Class63PanelOneEarlyPivot7
import PeriodicAcoustic.Class63PanelOneEarlyPivot8
import PeriodicAcoustic.Class63PanelOneEarlyPivot9
import PeriodicAcoustic.Class63PanelOneEarlyPivot10
import PeriodicAcoustic.Class63PanelOneEarlyPivot11

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

private def initialPanelOne := presetInitial208 0 false

private def panelOneStateAfterFirst := applyRecordedPivotCorrections208 initialPanelOne panelOneRecordedPivotCorrections

private def panelOneStateAfterTwo := applyRecordedPivotCorrections208 panelOneStateAfterFirst panelOneSecondRecordedPivotCorrections

private def earlySeries : List RecordedPivot208 := [panelOneEarlyPivot2,panelOneEarlyPivot3,panelOneEarlyPivot4,panelOneEarlyPivot5,panelOneEarlyPivot6,panelOneEarlyPivot7,panelOneEarlyPivot8,panelOneEarlyPivot9,panelOneEarlyPivot10,panelOneEarlyPivot11]

private def pivotZero : DyadicInterval := ⟨-284329219136194308025625307003782115125200206372175449662053378,-284329219136194308025625307003782115125200206372175449662053377⟩

private def pivotOne : DyadicInterval := ⟨-284329219136194308025625307003782115125200206372175449662053378,-284329219136194308025625307003782115125200206372175449662053377⟩

set_option maxRecDepth 5000 in
private theorem firstCorrectionsLateColumns :
    (panelOneRecordedPivotCorrections.map (fun e => e.1.2)).all (fun j => decide (12 ≤ j)) = true := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem secondCorrectionsLateColumns :
    (panelOneSecondRecordedPivotCorrections.map (fun e => e.1.2)).all (fun j => decide (12 ≤ j)) = true := by
  decide +kernel

private theorem preservesColumnsBelowTwelve (S : LowerTriangle) (C : Cached208Entries)
    (h : (C.map (fun e => e.1.2)).all (fun j => decide (12 ≤ j)) = true)
    (i j : ℕ) (hj : j < 12) :
    lookup (applyRecordedPivotCorrections208 S C) i j = lookup S i j := by
  apply lookup_applyRecordedPivotCorrections208_of_key_absent
  intro hm
  obtain ⟨e,he,hPair⟩ := List.mem_map.mp hm
  have hjEq : e.1.2 = j := congrArg Prod.snd hPair
  have hMem : j ∈ C.map (fun e => e.1.2) := List.mem_map.mpr ⟨e,he,hjEq⟩
  exact (Nat.not_le_of_lt hj) (of_decide_eq_true (List.all_eq_true.mp h j hMem))

private theorem earlySeriesColumns (j : Fin earlySeries.length) (i : ℕ)
    (hji : 2+j.val ≤ i) (hi : i < 624) :
    lookup panelOneStateAfterTwo i (2+j.val) = earlySeries[j.val].column i := by
  have hj := j.isLt
  change j.val < 10 at hj
  have hEarly : 2+j.val < 12 := by omega
  unfold panelOneStateAfterTwo panelOneStateAfterFirst
  rw [preservesColumnsBelowTwelve _ _ secondCorrectionsLateColumns i (2+j.val) hEarly,
    preservesColumnsBelowTwelve _ _ firstCorrectionsLateColumns i (2+j.val) hEarly]
  fin_cases j
  · exact panelOneEarlyPivot2_column i hji hi
  · exact panelOneEarlyPivot3_column i hji hi
  · exact panelOneEarlyPivot4_column i hji hi
  · exact panelOneEarlyPivot5_column i hji hi
  · exact panelOneEarlyPivot6_column i hji hi
  · exact panelOneEarlyPivot7_column i hji hi
  · exact panelOneEarlyPivot8_column i hji hi
  · exact panelOneEarlyPivot9_column i hji hi
  · exact panelOneEarlyPivot10_column i hji hi
  · exact panelOneEarlyPivot11_column i hji hi

private theorem earlySeriesSupport (j : Fin earlySeries.length) (i : ℕ)
    (hji : 2+j.val < i) :
    i ∈ earlySeries[j.val].activeRows ↔ earlySeries[j.val].column i ≠ zeroRect := by
  fin_cases j
  · exact panelOneEarlyPivot2_support i hji
  · exact panelOneEarlyPivot3_support i hji
  · exact panelOneEarlyPivot4_support i hji
  · exact panelOneEarlyPivot5_support i hji
  · exact panelOneEarlyPivot6_support i hji
  · exact panelOneEarlyPivot7_support i hji
  · exact panelOneEarlyPivot8_support i hji
  · exact panelOneEarlyPivot9_support i hji
  · exact panelOneEarlyPivot10_support i hji
  · exact panelOneEarlyPivot11_support i hji

private theorem earlySeriesChecks (j : Fin earlySeries.length) :
    checkRecordedPivotCorrections208 624 (2+j.val) earlySeries[j.val].column earlySeries[j.val].pivot
      earlySeries[j.val].activeRows earlySeries[j.val].corrections = true := by
  fin_cases j
  · exact panelOneEarlyPivot2_check
  · exact panelOneEarlyPivot3_check
  · exact panelOneEarlyPivot4_check
  · exact panelOneEarlyPivot5_check
  · exact panelOneEarlyPivot6_check
  · exact panelOneEarlyPivot7_check
  · exact panelOneEarlyPivot8_check
  · exact panelOneEarlyPivot9_check
  · exact panelOneEarlyPivot10_check
  · exact panelOneEarlyPivot11_check

private theorem earlySeriesNoCross (u v : Fin earlySeries.length) (h : u < v) :
    earlySeries[u.val].column (2+v.val) = zeroRect := by
  have hv := v.isLt
  change v.val < 10 at hv
  have hEarly : 2+v.val < 12 := by omega
  have huv : u.val < v.val := h
  fin_cases u
  · exact panelOneEarlyPivot2_zero_before_twelve hEarly (by change 0 < v.val at huv; omega)
  · exact panelOneEarlyPivot3_zero_before_twelve hEarly (by change 1 < v.val at huv; omega)
  · exact panelOneEarlyPivot4_zero_before_twelve hEarly (by change 2 < v.val at huv; omega)
  · exact panelOneEarlyPivot5_zero_before_twelve hEarly (by change 3 < v.val at huv; omega)
  · exact panelOneEarlyPivot6_zero_before_twelve hEarly (by change 4 < v.val at huv; omega)
  · exact panelOneEarlyPivot7_zero_before_twelve hEarly (by change 5 < v.val at huv; omega)
  · exact panelOneEarlyPivot8_zero_before_twelve hEarly (by change 6 < v.val at huv; omega)
  · exact panelOneEarlyPivot9_zero_before_twelve hEarly (by change 7 < v.val at huv; omega)
  · exact panelOneEarlyPivot10_zero_before_twelve hEarly (by change 8 < v.val at huv; omega)
  · exact panelOneEarlyPivot11_zero_before_twelve hEarly (by change 9 < v.val at huv; omega)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2000000 in
theorem actualPanelOneReplay_afterRecordedPrefix12 :
    presetReplay208 0 false =
      (replayFrom208 624 12 612 (applyRecordedPivots208 panelOneStateAfterTwo earlySeries)).map
        ((([pivotZero,pivotOne] ++ earlySeries.map RecordedPivot208.pivot)) ++ ·) := by
  rw [actualPanelOneReplay_afterRecordedSecondPivot]
  change (replayFrom208 624 2 (earlySeries.length+612) panelOneStateAfterTwo).map
    (fun ps => pivotZero :: pivotOne :: ps) = _
  rw [replayFrom208_of_independentRecordedPivots earlySeries (by decide)
    earlySeriesColumns (fun j i hji _ => earlySeriesSupport j i hji)
    earlySeriesChecks earlySeriesNoCross]
  have hMap (z : Except ℕ (List DyadicInterval)) :
      (z.map ((earlySeries.map RecordedPivot208.pivot) ++ ·)).map
          (fun ps => pivotZero :: pivotOne :: ps) =
        z.map ((([pivotZero,pivotOne] ++ earlySeries.map RecordedPivot208.pivot)) ++ ·) := by
    cases z <;> rfl
  exact hMap _

#print axioms actualPanelOneReplay_afterRecordedPrefix12

end PeriodicAcoustic.Class63.Dyadic208
