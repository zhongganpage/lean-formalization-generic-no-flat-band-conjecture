import PeriodicAcoustic.Class52IntervalKernelReplay

/-! A replay chunk returns both the pivot enclosures it consumed and a
serializable state for its checked continuation. -/

namespace PeriodicAcoustic.Class52.IntervalReplay.Kernel

abbrev CachedRows := List (ℕ × List (ℕ × DyadicComplexRect))

def cacheRows (S : Triangle) : CachedRows := (S.map fun _ row => row.toList).toList

def restoreRows (R : CachedRows) : Triangle :=
  (Std.TreeMap.ofList R compare).map fun _ row => Std.TreeMap.ofList row compare

private theorem getElem?_ofList_toList {V : Type} (T : Std.TreeMap ℕ V) (k : ℕ) :
    (Std.TreeMap.ofList T.toList)[k]? = T[k]? := by
  cases h : T[k]? with
  | none =>
      apply Std.TreeMap.getElem?_ofList_of_contains_eq_false
      apply Bool.eq_false_iff.mpr
      intro hm
      obtain ⟨⟨k',v⟩, hv, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
      have hn := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hv
      rw [h] at hn
      cases hn
  | some v =>
      apply Std.TreeMap.getElem?_ofList_of_mem (Nat.compare_eq_eq.mpr rfl)
        T.distinct_keys_toList
      exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h

theorem lookup_restore_cacheRows (S : Triangle) (i j : ℕ) :
    lookup (restoreRows (cacheRows S)) i j = lookup S i j := by
  unfold lookup restoreRows cacheRows
  simp only [Std.TreeMap.getD_eq_getD_getElem?, Std.TreeMap.getElem?_map,
    getElem?_ofList_toList]
  cases h : S[i]? with
  | none => rfl
  | some row =>
      change ((Std.TreeMap.ofList row.toList)[j]?).getD zeroRect = (row[j]?).getD zeroRect
      rw [getElem?_ofList_toList]

def runChunk (n k : ℕ) : ℕ → Triangle → Except ℕ (List DyadicInterval × Triangle)
  | 0, S => .ok ([],S)
  | fuel+1, S =>
      let pivot := (lookup S k k).re
      if 0 < pivot.lo ∨ pivot.hi < 0 then
        (runChunk n (k+1) fuel (step n k S)).map (fun out => (pivot :: out.1, out.2))
      else .error k

/-- Exhausting the first chunk and its continuation uses the same
source pivot order as the single replay. -/
theorem replayFrom_add_eq_runChunk (n k m fuel : ℕ) (S : Triangle) :
    replayFrom n k (m+fuel) S =
      (runChunk n k m S).bind fun out =>
        (replayFrom n (k+m) fuel out.2).map (out.1 ++ ·) := by
  induction m generalizing k S with
  | zero =>
      simp only [Nat.zero_add, Nat.add_zero, runChunk, Except.bind, List.nil_append]
      cases replayFrom n k fuel S <;> rfl
  | succ m ih =>
      rw [Nat.succ_add, replayFrom, runChunk]
      split
      · rw [ih]
        have hk : k + (m+1) = (k+1)+m := by omega
        rw [hk]
        cases h : runChunk n (k+1) m (step n k S) with
        | error e => rfl
        | ok out =>
            rcases out with ⟨p,T⟩
            cases hs : replayFrom n (k+1+m) fuel T <;> simp [Except.map, Except.bind, hs]
      · rfl

private def SameActive (n k : ℕ) (S T : Triangle) : Prop :=
  ∀ i j, k ≤ j → j ≤ i → i < n → lookup S i j = lookup T i j

private theorem sameActive_step {n k : ℕ} {S T : Triangle} (h : SameActive n k S T) :
    SameActive n (k+1) (step n k S) (step n k T) := by
  intro i j hkj hji hi
  rw [lookup_step n k S hkj hji hi, lookup_step n k T hkj hji hi,
    h i j (by omega) hji hi, h i k le_rfl (by omega) hi,
    h j k le_rfl (by omega) (by omega), h k k le_rfl le_rfl (by omega)]

private theorem replayFrom_eq_of_sameActive
    {n k fuel : ℕ} {S T : Triangle} (hlen : k+fuel ≤ n)
    (h : SameActive n k S T) :
    replayFrom n k fuel S = replayFrom n k fuel T := by
  induction fuel generalizing k S T with
  | zero => rfl
  | succ fuel ih =>
      have hk : k < n := by omega
      simp only [replayFrom, h k k le_rfl le_rfl hk, ih (by omega) (sameActive_step h)]

/-- This output can be reduced against an ordinary list of integers
and pivot rectangles without deciding equality of tree internals. -/
def cachedChunk (n k fuel : ℕ) (S : Triangle) : Except ℕ (List DyadicInterval × CachedRows) :=
  (runChunk n k fuel S).map (fun out => (out.1, cacheRows out.2))

/-- A rechecked cached state can be fed to a later chunk. The theorem
also rechecks that the accepted pivots belong to the original replay. -/
theorem replayFrom_of_cachedChunk {n k m fuel : ℕ} {S : Triangle}
    {p : List DyadicInterval} {R : CachedRows} (hlen : k+m+fuel ≤ n)
    (hChunk : cachedChunk n k m S = .ok (p,R)) :
    replayFrom n k (m+fuel) S =
      (replayFrom n (k+m) fuel (restoreRows R)).map (p ++ ·) := by
  rw [replayFrom_add_eq_runChunk]
  unfold cachedChunk at hChunk
  cases hc : runChunk n k m S with
  | error e => simp [hc, Except.map] at hChunk
  | ok out =>
      rcases out with ⟨p',T⟩
      simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at hChunk
      rcases hChunk with ⟨rfl,rfl⟩
      change (replayFrom n (k+m) fuel T).map (p' ++ ·) = _
      rw [replayFrom_eq_of_sameActive hlen (T := restoreRows (cacheRows T))]
      intro i j _ _ _
      exact (lookup_restore_cacheRows T i j).symm

end PeriodicAcoustic.Class52.IntervalReplay.Kernel
