import PeriodicAcoustic.Class63KernelReplayChunks208

/-! A continuation supplied as sparse key-value data can be checked on the
active lower triangle without requiring the same hash-table enumeration. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

private def activeEntriesMatch208 (n k : ℕ) (S T : LowerTriangle) : Bool :=
  (cacheActive208 n k S).all fun entry =>
    decide (lookup T entry.1.1 entry.1.2 = entry.2)

/-- Compare the values on both sides at all active keys that either side stores. -/
def checkActiveCache208 (n k : ℕ) (S T : LowerTriangle) : Bool :=
  activeEntriesMatch208 n k S T && activeEntriesMatch208 n k T S

private theorem mem_cacheActive208_of_getElem {n k i j : ℕ} {S : LowerTriangle}
    {z : DyadicComplexRect} (hkj : k ≤ j) (hji : j ≤ i) (hi : i < n)
    (hEntry : S[(i,j)]? = some z) : ((i,j),z) ∈ cacheActive208 n k S := by
  unfold cacheActive208
  apply Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
  simp [hEntry,hkj,hji,hi]

private theorem lookup_eq_of_activeEntryMatch {n k i j : ℕ} {S T : LowerTriangle}
    {z : DyadicComplexRect} (hkj : k ≤ j) (hji : j ≤ i) (hi : i < n)
    (hEntry : S[(i,j)]? = some z) (hMatch : activeEntriesMatch208 n k S T = true) :
    lookup T i j = lookup S i j := by
  have hm := mem_cacheActive208_of_getElem hkj hji hi hEntry
  unfold activeEntriesMatch208 at hMatch
  calc
    lookup T i j = z := of_decide_eq_true (List.all_eq_true.mp hMatch ((i,j),z) hm)
    _ = lookup S i j := by simp [lookup,Std.HashMap.getD_eq_getD_getElem?,hEntry]

theorem lookup_eq_of_checkActiveCache208 {n k i j : ℕ} {S T : LowerTriangle}
    (hCheck : checkActiveCache208 n k S T = true)
    (hkj : k ≤ j) (hji : j ≤ i) (hi : i < n) :
    lookup S i j = lookup T i j := by
  unfold checkActiveCache208 at hCheck
  rw [Bool.and_eq_true] at hCheck
  obtain ⟨hST,hTS⟩ := hCheck
  cases hS : S[(i,j)]? with
  | some z => exact (lookup_eq_of_activeEntryMatch hkj hji hi hS hST).symm
  | none =>
    cases hT : T[(i,j)]? with
    | some z => exact lookup_eq_of_activeEntryMatch hkj hji hi hT hTS
    | none => simp [lookup,Std.HashMap.getD_eq_getD_getElem?,hS,hT]

private theorem active_lookup_of_mem_cache {n k i j : ℕ} {S : LowerTriangle}
    {z : DyadicComplexRect} (hEntry : ((i,j),z) ∈ cacheActive208 n k S) :
    k ≤ j ∧ j ≤ i ∧ i < n ∧ lookup S i j = z := by
  unfold cacheActive208 at hEntry
  have hGet := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hEntry
  rw [Std.HashMap.getElem?_filter'] at hGet
  cases hOld : S[(i,j)]? with
  | none => simp [hOld] at hGet
  | some value =>
    by_cases hRange : k ≤ j ∧ j ≤ i ∧ i < n
    · have hv : value = z := by simpa [hOld,hRange] using hGet
      obtain ⟨hk,hji,hi⟩ := hRange
      exact ⟨hk,hji,hi,by simp [lookup,Std.HashMap.getD_eq_getD_getElem?,hOld,hv]⟩
    · simp [hOld,hRange] at hGet

private theorem activeEntriesMatch208_of_lookup_eq {n k : ℕ} {S T : LowerTriangle}
    (h : ∀ i j, k ≤ j → j ≤ i → i < n → lookup S i j = lookup T i j) :
    activeEntriesMatch208 n k S T = true := by
  apply List.all_eq_true.mpr
  rintro ⟨⟨i,j⟩,z⟩ hEntry
  obtain ⟨hk,hji,hi,hValue⟩ := active_lookup_of_mem_cache hEntry
  exact decide_eq_true ((h i j hk hji hi).symm.trans hValue)

theorem checkActiveCache208_eq_true_iff {n k : ℕ} {S T : LowerTriangle} :
    checkActiveCache208 n k S T = true ↔
      ∀ i j, k ≤ j → j ≤ i → i < n → lookup S i j = lookup T i j := by
  constructor
  · intro h i j
    exact lookup_eq_of_checkActiveCache208 h
  · intro h
    rw [checkActiveCache208,Bool.and_eq_true]
    exact ⟨activeEntriesMatch208_of_lookup_eq h,
      activeEntriesMatch208_of_lookup_eq (fun i j hk hji hi => (h i j hk hji hi).symm)⟩

private theorem step208_eq_on_activeLookups {n k : ℕ} {S T : LowerTriangle}
    (h : ∀ i j, k ≤ j → j ≤ i → i < n → lookup S i j = lookup T i j)
    (i j : ℕ) (hkj : k+1 ≤ j) (hji : j ≤ i) (hi : i < n) :
    lookup (step208 n k S) i j = lookup (step208 n k T) i j := by
  have hk : k < j := hkj
  have hI := h i k le_rfl (hk.le.trans hji) hi
  have hJ := h j k le_rfl hk.le (hji.trans_lt hi)
  have hK := h k k le_rfl le_rfl (hk.trans (hji.trans_lt hi))
  have hIJ := h i j hk.le hji hi
  rw [lookup_step208 n k S hk hji hi,lookup_step208 n k T hk hji hi,hI,hJ,hIJ]
  split
  · rfl
  · let correct (a b c p : DyadicComplexRect) :=
      let z := schurUpdate a b c p.re
      if i = j then realDiagonal z else z
    change correct (lookup S i j) (lookup S i k) (lookup S j k) (lookup S k k) =
      correct (lookup T i j) (lookup T i k) (lookup T j k) (lookup T k k)
    rw [hIJ,hI,hJ,hK]

theorem replayFrom208_eq_of_activeLookups {n k fuel : ℕ} {S T : LowerTriangle}
    (hlen : k+fuel ≤ n)
    (h : ∀ i j, k ≤ j → j ≤ i → i < n → lookup S i j = lookup T i j) :
    replayFrom208 n k fuel S = replayFrom208 n k fuel T := by
  induction fuel generalizing k S T with
  | zero => rfl
  | succ fuel ih =>
    have hk : k < n := by omega
    simp only [replayFrom208,h k k le_rfl le_rfl hk,
      ih (by omega) (step208_eq_on_activeLookups h)]

/-- Verify the pivot list and the sparse active state supplied for the end
of this chunk. The certificate records use the usual hash-map lookup. -/
def checkContinuationChunk208 (n k m : ℕ) (S : LowerTriangle) (p : List DyadicInterval)
    (R : Cached208Entries) : Bool :=
  match runChunk208 n k m S with
  | .error _ => false
  | .ok out => decide (out.1 = p) && checkActiveCache208 n (k+m) out.2 (restore208 R)

theorem replayFrom208_of_checkContinuationChunk {n k m fuel : ℕ} {S : LowerTriangle}
    {p : List DyadicInterval} {R : Cached208Entries} (hlen : k+m+fuel ≤ n)
    (hCheck : checkContinuationChunk208 n k m S p R = true) :
    replayFrom208 n k (m+fuel) S =
      (replayFrom208 n (k+m) fuel (restore208 R)).map (p ++ ·) := by
  rw [replayFrom208_add_eq_runChunk]
  unfold checkContinuationChunk208 at hCheck
  cases hRun : runChunk208 n k m S with
  | error e => simp [hRun] at hCheck
  | ok out =>
    obtain ⟨p',T⟩ := out
    simp only [hRun,Bool.and_eq_true] at hCheck
    obtain ⟨hP,hCache⟩ := hCheck
    have hp : p' = p := of_decide_eq_true hP
    rw [Except.bind,hp,replayFrom208_eq_of_activeLookups hlen
      (fun _ _ => lookup_eq_of_checkActiveCache208 hCache)]

end PeriodicAcoustic.Class63.Dyadic208
