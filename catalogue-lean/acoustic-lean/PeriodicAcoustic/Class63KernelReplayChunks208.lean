import PeriodicAcoustic.Class63Interval208Replay

/-! Recheck a short 208-bit replay together with its sparse active
state, then continue the original exact replay on the restored cache. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

abbrev Cached208Entries := List ((ℕ × ℕ) × DyadicComplexRect)

def restore208 (R : Cached208Entries) : LowerTriangle := Std.HashMap.ofList R

def cacheActive208 (n k : ℕ) (S : LowerTriangle) : Cached208Entries :=
  (S.filter (fun ij _ => decide (k ≤ ij.2 ∧ ij.2 ≤ ij.1 ∧ ij.1 < n))).toList

private theorem getElem?_restore_toList (S : LowerTriangle) (q : ℕ × ℕ) :
    (restore208 S.toList)[q]? = S[q]? := by
  cases hs : S[q]? with
  | none =>
      apply Std.HashMap.getElem?_ofList_of_contains_eq_false
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨⟨q',v⟩,hm,rfl⟩ :=
        List.mem_map.mp (List.contains_iff_mem.mp h)
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some,hs] at hm
      cases hm
  | some v =>
      exact Std.HashMap.getElem?_ofList_of_mem (by simp) S.distinct_keys_toList
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hs)

theorem lookup_restore_cacheActive208 (n k : ℕ) (S : LowerTriangle) {i j : ℕ}
    (hkj : k ≤ j) (hji : j ≤ i) (hi : i < n) :
    lookup (restore208 (cacheActive208 n k S)) i j = lookup S i j := by
  unfold cacheActive208 lookup
  simp only [Std.HashMap.getD_eq_getD_getElem?,getElem?_restore_toList]
  rw [← Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getD_filter']
  simp only [hkj,hji,hi,and_self,decide_true]
  cases S[(i,j)]? <;> rfl

private def SameActive208 (n k : ℕ) (S T : LowerTriangle) : Prop :=
  ∀ i j, k ≤ j → j ≤ i → i < n → lookup S i j = lookup T i j

private theorem sameActive208_step {n k : ℕ} {S T : LowerTriangle}
    (h : SameActive208 n k S T) :
    SameActive208 n (k+1) (step208 n k S) (step208 n k T) := by
  intro i j hkj hji hi
  have hI := h i k le_rfl (by omega) hi
  have hJ := h j k le_rfl (by omega) (hji.trans_lt hi)
  have hK := h k k le_rfl le_rfl (by omega)
  have hIJ := h i j (by omega) hji hi
  rw [lookup_step208 n k S hkj hji hi,lookup_step208 n k T hkj hji hi,hI,hJ,hIJ]
  split
  · rfl
  · change (if i = j then realDiagonal
        (schurUpdate (lookup S i j) (lookup S i k) (lookup S j k) (lookup S k k).re)
      else schurUpdate (lookup S i j) (lookup S i k) (lookup S j k) (lookup S k k).re) =
      (if i = j then realDiagonal
        (schurUpdate (lookup T i j) (lookup T i k) (lookup T j k) (lookup T k k).re)
      else schurUpdate (lookup T i j) (lookup T i k) (lookup T j k) (lookup T k k).re)
    rw [hIJ,hI,hJ,hK]

private theorem replayFrom208_eq_of_sameActive {n k fuel : ℕ} {S T : LowerTriangle}
    (hlen : k+fuel ≤ n) (h : SameActive208 n k S T) :
    replayFrom208 n k fuel S = replayFrom208 n k fuel T := by
  induction fuel generalizing k S T with
  | zero => rfl
  | succ fuel ih =>
    have hk : k < n := by omega
    simp only [replayFrom208,h k k le_rfl le_rfl hk,ih (by omega) (sameActive208_step h)]

/-- A separately checked initial cache needs equality only on the
relevant lower triangle of the original finite section. -/
theorem replay208_eq_of_initialLookups {n : ℕ} {S T : LowerTriangle}
    (h : ∀ i j, j ≤ i → i < n → lookup S i j = lookup T i j) :
    replay208 n S = replay208 n T := by
  exact replayFrom208_eq_of_sameActive (by simp : 0+n ≤ n) (fun i j _ hji hi => h i j hji hi)


def runChunk208 (n k : ℕ) : ℕ → LowerTriangle → Except ℕ (List DyadicInterval × LowerTriangle)
  | 0, S => .ok ([],S)
  | fuel+1, S =>
    let p := (lookup S k k).re
    if 0 < p.lo ∨ p.hi < 0 then
      (runChunk208 n (k+1) fuel (step208 n k S)).map (fun out => (p :: out.1,out.2))
    else .error k

theorem replayFrom208_add_eq_runChunk (n k m fuel : ℕ) (S : LowerTriangle) :
    replayFrom208 n k (m+fuel) S =
      (runChunk208 n k m S).bind fun out =>
        (replayFrom208 n (k+m) fuel out.2).map (out.1 ++ ·) := by
  induction m generalizing k S with
  | zero =>
    simp only [Nat.zero_add,Nat.add_zero,runChunk208,Except.bind,List.nil_append]
    cases replayFrom208 n k fuel S <;> rfl
  | succ m ih =>
    rw [Nat.succ_add,replayFrom208,runChunk208]
    split
    · rw [ih]
      have hk : k+(m+1) = (k+1)+m := by omega
      rw [hk]
      cases h : runChunk208 n (k+1) m (step208 n k S) with
      | error e => rfl
      | ok out =>
        rcases out with ⟨p,T⟩
        cases hs : replayFrom208 n (k+1+m) fuel T <;> simp [Except.map,Except.bind,hs]
    · rfl

def cachedChunk208 (n k m : ℕ) (S : LowerTriangle) :
    Except ℕ (List DyadicInterval × Cached208Entries) :=
  (runChunk208 n k m S).map (fun out => (out.1,cacheActive208 n (k+m) out.2))

theorem replayFrom208_of_cachedChunk {n k m fuel : ℕ} {S : LowerTriangle}
    {p : List DyadicInterval} {R : Cached208Entries} (hlen : k+m+fuel ≤ n)
    (hChunk : cachedChunk208 n k m S = .ok (p,R)) :
    replayFrom208 n k (m+fuel) S =
      (replayFrom208 n (k+m) fuel (restore208 R)).map (p ++ ·) := by
  rw [replayFrom208_add_eq_runChunk]
  unfold cachedChunk208 at hChunk
  cases hc : runChunk208 n k m S with
  | error e => simp [hc,Except.map] at hChunk
  | ok out =>
    rcases out with ⟨p',T⟩
    simp only [hc,Except.map,Except.ok.injEq,Prod.mk.injEq] at hChunk
    rcases hChunk with ⟨rfl,rfl⟩
    change (replayFrom208 n (k+m) fuel T).map (p' ++ ·) = _
    rw [replayFrom208_eq_of_sameActive hlen (T := restore208 (cacheActive208 n (k+m) T))]
    intro i j hkj hji hi
    exact (lookup_restore_cacheActive208 n (k+m) T hkj hji hi).symm

end PeriodicAcoustic.Class63.Dyadic208
