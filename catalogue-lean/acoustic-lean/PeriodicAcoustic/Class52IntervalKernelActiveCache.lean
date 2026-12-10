import PeriodicAcoustic.Class52IntervalKernelPrefix

/-! A cached continuation can drop every eliminated row and column.
Its next chunk still certifies the original replay. -/

namespace PeriodicAcoustic.Class52.IntervalReplay.Kernel

/-- Keep only entries whose two slots are still active. -/
def activeTriangle (k : ℕ) (S : Triangle) : Triangle :=
  S.filterMap fun i row =>
    if k ≤ i then some (row.filter fun j _ => decide (k ≤ j)) else none

theorem lookup_activeTriangle (k : ℕ) (S : Triangle) (i j : ℕ) :
    lookup (activeTriangle k S) i j =
      if k ≤ i ∧ k ≤ j then lookup S i j else zeroRect := by
  unfold lookup activeTriangle
  rw [Std.TreeMap.getD_filterMap']
  cases hr : S[i]? with
  | none => simp [hr,Std.TreeMap.getD_eq_getD_getElem?]
  | some row =>
      by_cases hi : k ≤ i
      · by_cases hj : k ≤ j
        · simp [hi,hj,hr,Std.TreeMap.getD_eq_getD_getElem?]
          cases row[j]? <;> rfl
        · simp [hi,hj,Std.TreeMap.getD_eq_getD_getElem?]
      · simp [hi,Std.TreeMap.getD_eq_getD_getElem?]

/-- Serialize the pivots and only the part of the state used after this chunk. -/
def activeCachedChunk (n k fuel : ℕ) (S : Triangle) : Except ℕ (List DyadicInterval × CachedRows) :=
  (runChunk n k fuel S).map fun out => (out.1,cacheRows (activeTriangle (k+fuel) out.2))

/-- Elimination using a certified pruned continuation computes the same
subsequent pivots in the same source order. -/
theorem replayFrom_of_activeCachedChunk {n k m fuel : ℕ} {S : Triangle}
    {p : List DyadicInterval} {R : CachedRows} (hlen : k+m+fuel ≤ n)
    (hChunk : activeCachedChunk n k m S = .ok (p,R)) :
    replayFrom n k (m+fuel) S =
      (replayFrom n (k+m) fuel (restoreRows R)).map (p ++ ·) := by
  rw [replayFrom_add_eq_runChunk]
  unfold activeCachedChunk at hChunk
  cases hc : runChunk n k m S with
  | error e => simp [hc,Except.map] at hChunk
  | ok out =>
      rcases out with ⟨p',T⟩
      simp only [hc,Except.map,Except.ok.injEq,Prod.mk.injEq] at hChunk
      rcases hChunk with ⟨rfl,rfl⟩
      change (replayFrom n (k+m) fuel T).map (p' ++ ·) = _
      congr 1
      apply replayFrom_eq_of_agreesOnLeading (le_refl n) hlen
      intro i j hkj hji _
      rw [lookup_restore_cacheRows,lookup_activeTriangle,
        ite_eq_left ⟨hkj.trans hji,hkj⟩]

end PeriodicAcoustic.Class52.IntervalReplay.Kernel