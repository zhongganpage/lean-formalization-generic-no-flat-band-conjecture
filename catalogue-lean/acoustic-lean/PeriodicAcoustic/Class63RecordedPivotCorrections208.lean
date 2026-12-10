import PeriodicAcoustic.Class63SparseSchurStepCertificate208

/-! Store the corrections determined by one pivot column. A verified table
can update any state with that column, even when the other entries of
the state have not been serialized. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

def pivotCorrection208 (col : ℕ → DyadicComplexRect) (p : DyadicInterval) (i j : ℕ) : DyadicComplexRect :=
  mulRect (mulReal (col i) (inv p)) (col j).conj

def pivotCorrectionKeys208 (n k : ℕ) (rows : List ℕ) : List (ℕ × ℕ) :=
  (rows.product rows).filter fun q => decide (k < q.2 ∧ q.2 ≤ q.1 ∧ q.1 < n)

theorem mem_pivotCorrectionKeys208 {n k i j : ℕ} {rows : List ℕ} :
    (i,j) ∈ pivotCorrectionKeys208 n k rows ↔
      i ∈ rows ∧ j ∈ rows ∧ k < j ∧ j ≤ i ∧ i < n := by
  have hProd : (i,j) ∈ rows.product rows ↔ i ∈ rows ∧ j ∈ rows := List.mem_product
  simp only [pivotCorrectionKeys208,List.mem_filter,hProd,decide_eq_true_eq,and_assoc]

private def correctedPivotEntry208 (S : LowerTriangle) (e : (ℕ × ℕ) × DyadicComplexRect) :
    (ℕ × ℕ) × DyadicComplexRect :=
  let z := (lookup S e.1.1 e.1.2).sub e.2
  (e.1,if e.1.1 = e.1.2 then realDiagonal z else z)

def applyRecordedPivotCorrections208 (S : LowerTriangle) (C : Cached208Entries) : LowerTriangle :=
  S.insertMany (C.map (correctedPivotEntry208 S))

def checkRecordedPivotCorrections208 (n k : ℕ) (col : ℕ → DyadicComplexRect) (p : DyadicInterval)
    (rows : List ℕ) (C : Cached208Entries) : Bool :=
  decide ((col k).re = p ∧ (0 < p.lo ∨ p.hi < 0)) &&
    (decide (C.map Prod.fst = pivotCorrectionKeys208 n k rows) &&
      (decide (C.Pairwise fun a b => (a.1 == b.1) = false) &&
        C.all fun e => decide (e.2 = pivotCorrection208 col p e.1.1 e.1.2)))

theorem replayFrom208_of_checkRecordedPivotCorrections {n k fuel : ℕ} {S : LowerTriangle}
    {col : ℕ → DyadicComplexRect} {p : DyadicInterval} {rows : List ℕ} {C : Cached208Entries}
    (hlen : k+1+fuel ≤ n)
    (hColumn : ∀ i, k ≤ i → i < n → lookup S i k = col i)
    (hSupport : ∀ i, k < i → i < n → (i ∈ rows ↔ col i ≠ zeroRect))
    (hCheck : checkRecordedPivotCorrections208 n k col p rows C = true) :
    replayFrom208 n k (fuel+1) S =
      (replayFrom208 n (k+1) fuel (applyRecordedPivotCorrections208 S C)).map (p :: ·) := by
  simp only [checkRecordedPivotCorrections208,Bool.and_eq_true,decide_eq_true_eq] at hCheck
  obtain ⟨⟨hPivot,hSign⟩,hKeys,hDistinct,hValues⟩ := hCheck
  have hk : k < n := by omega
  rw [replayFrom208,hColumn k le_rfl hk,hPivot,ite_eq_left hSign]
  congr 1
  apply replayFrom208_eq_of_activeLookups hlen
  intro i j hkj hji hi
  have hkj' : k < j := hkj
  have hki : k < i := hkj'.trans_le hji
  have hj : j < n := hji.trans_lt hi
  rw [lookup_step208_eq_sparseSchurEntry n k S hkj' hji hi]
  unfold sparseSchurEntry208
  rw [hColumn i hki.le hi,hColumn j hkj'.le hj,hColumn k le_rfl hk,hPivot]
  by_cases hZero : col i = zeroRect ∨ col j = zeroRect
  · rw [ite_eq_left hZero]
    symm
    apply Std.HashMap.getD_insertMany_list_of_contains_eq_false
    simp only [List.map_map,Function.comp_def,correctedPivotEntry208,hKeys]
    apply Bool.eq_false_iff.mpr
    intro hMem
    obtain ⟨hI,hJ,_,_,_⟩ := mem_pivotCorrectionKeys208.mp (List.contains_iff_mem.mp hMem)
    rcases hZero with hI' | hJ'
    · exact ((hSupport i hki hi).mp hI) hI'
    · exact ((hSupport j hkj' hj).mp hJ) hJ'
  · rw [ite_eq_right hZero]
    obtain ⟨hI,hJ⟩ := not_or.mp hZero
    have hMem : (i,j) ∈ C.map Prod.fst := by
      rw [hKeys]
      exact mem_pivotCorrectionKeys208.mpr ⟨(hSupport i hki hi).mpr hI,
        (hSupport j hkj' hj).mpr hJ,hkj',hji,hi⟩
    obtain ⟨⟨key,z⟩,hEntry,hKey⟩ := List.mem_map.mp hMem
    change key = (i,j) at hKey
    subst key
    have hz : z = pivotCorrection208 col p i j := of_decide_eq_true
      (List.all_eq_true.mp hValues ((i,j),z) hEntry)
    have hD : (C.map (correctedPivotEntry208 S)).Pairwise (fun a b => (a.1 == b.1) = false) := by
      simpa only [List.pairwise_map,correctedPivotEntry208] using hDistinct
    have hWritten :
        correctedPivotEntry208 S ((i,j),z) ∈ C.map (correctedPivotEntry208 S) :=
      List.mem_map.mpr ⟨((i,j),z),hEntry,rfl⟩
    have hLookup := Std.HashMap.getD_insertMany_list_of_mem (m := S)
      (fallback := zeroRect) (k' := (i,j)) (by simp) hD hWritten
    change lookup (applyRecordedPivotCorrections208 S C) i j =
      (if i = j then realDiagonal ((lookup S i j).sub z) else (lookup S i j).sub z) at hLookup
    rw [hLookup,hz]
    rfl

end PeriodicAcoustic.Class63.Dyadic208
