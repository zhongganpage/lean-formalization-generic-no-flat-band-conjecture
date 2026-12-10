import PeriodicAcoustic.Class52IntervalReplay
import Std.Data.TreeMap.Lemmas

/-! An ordered sparse store for interval elimination. Its operations reduce
in the kernel. The replay agrees with the hash-map implementation on the
active lower triangle at every pivot. -/

namespace PeriodicAcoustic.Class52
namespace IntervalReplay.Kernel

abbrev Row := Std.TreeMap ℕ DyadicComplexRect
abbrev Triangle := Std.TreeMap ℕ Row

def lookup (S : Triangle) (i j : ℕ) : DyadicComplexRect :=
  (S.getD i ∅).getD j zeroRect

private def writeEntry (row : Row) (j : ℕ) (z : DyadicComplexRect) : Row :=
  if z = zeroRect then row.erase j else row.insert j z

private theorem lookup_writeEntry (row : Row) (j c : ℕ) (z : DyadicComplexRect) :
    (writeEntry row j z).getD c zeroRect =
      if c = j then z else row.getD c zeroRect := by
  by_cases hcj : c = j
  · subst c
    by_cases hz : z = zeroRect <;> simp [writeEntry, hz]
  · by_cases hz : z = zeroRect <;>
      simp [writeEntry, hz, Std.TreeMap.getD_insert, Std.TreeMap.getD_erase, hcj, Ne.symm hcj]

private def writeEntries (columns : List ℕ) (v : ℕ → DyadicComplexRect) (row : Row) : Row :=
  columns.foldl (fun state j => writeEntry state j (v j)) row

private theorem lookup_writeEntries (columns : List ℕ) (v : ℕ → DyadicComplexRect)
    (row : Row) (c : ℕ) :
    (writeEntries columns v row).getD c zeroRect =
      if c ∈ columns then v c else row.getD c zeroRect := by
  induction columns generalizing row with
  | nil => simp [writeEntries]
  | cons j columns ih =>
    change (writeEntries columns v (writeEntry row j (v j))).getD c zeroRect = _
    rw [ih, lookup_writeEntry]
    by_cases hc : c ∈ columns <;> by_cases hcj : c = j <;> simp [hc, hcj]

private def writeRow (columns : List ℕ) (i : ℕ) (v : ℕ → DyadicComplexRect)
    (S : Triangle) : Triangle :=
  S.insert i (writeEntries columns v (S.getD i ∅))

private theorem lookup_writeRow (columns : List ℕ) (i : ℕ) (v : ℕ → DyadicComplexRect)
    (S : Triangle) (r c : ℕ) :
    lookup (writeRow columns i v S) r c =
      if r = i ∧ c ∈ columns then v c else lookup S r c := by
  by_cases hri : r = i
  · subst r
    simp [writeRow, lookup, lookup_writeEntries]
  · simp [writeRow, lookup, Std.TreeMap.getD_insert, hri, Ne.symm hri]

private def writeRows (rows : List ℕ) (columns : ℕ → List ℕ)
    (v : ℕ → ℕ → DyadicComplexRect) (S : Triangle) : Triangle :=
  rows.foldl (fun state i => writeRow ((columns i).filter (· ≤ i)) i (v i) state) S

private theorem lookup_writeRows (rows : List ℕ) (columns : ℕ → List ℕ)
    (v : ℕ → ℕ → DyadicComplexRect) (S : Triangle) (r c : ℕ) :
    lookup (writeRows rows columns v S) r c =
      if r ∈ rows ∧ c ∈ columns r ∧ c ≤ r then v r c else lookup S r c := by
  induction rows generalizing S with
  | nil => simp [writeRows]
  | cons i rows ih =>
    change lookup (writeRows rows columns v
      (writeRow ((columns i).filter (· ≤ i)) i (v i) S)) r c = _
    rw [ih, lookup_writeRow]
    by_cases hri : r = i
    · subst i
      by_cases hc : c ∈ columns r <;> by_cases hle : c ≤ r <;> simp [hc, hle]
    · simp [hri]

/-- Initialize the retained lower-triangular candidates for each row. -/
def initialTriangle (n : ℕ) (columns : ℕ → List ℕ) (entry : ℕ → ℕ → DyadicComplexRect) :
    Triangle :=
  writeRows (List.range n) columns entry ∅

theorem lookup_initialize (n : ℕ) (columns : ℕ → List ℕ)
    (entry : ℕ → ℕ → DyadicComplexRect) {i j : ℕ} (hji : j ≤ i) (hi : i < n) :
    lookup (initialTriangle n columns entry) i j =
      if j ∈ columns i then entry i j else zeroRect := by
  rw [initialTriangle, lookup_writeRows]
  simp [hji, hi, lookup]

/-- The two stores need only agree on the entries that remain active. -/
def Agrees (n k : ℕ) (S : Triangle) (T : LowerTriangle) : Prop :=
  ∀ i j, k ≤ j → j ≤ i → i < n → lookup S i j = IntervalReplay.lookup T i j

theorem agrees_initialize (n : ℕ) (columns : ℕ → List ℕ)
    (entry : ℕ → ℕ → DyadicComplexRect) :
    Agrees n 0 (initialTriangle n columns entry) (initializeLowerCandidates n columns entry) := by
  intro i j _ hji hi
  rw [lookup_initialize n columns entry hji hi,
    lookup_initializeLowerCandidates n columns entry hji hi]

private def activeColumn (n k : ℕ) (S : Triangle) : List ℕ :=
  (List.range' (k + 1) (n - (k + 1))).filter (fun i => lookup S i k ≠ zeroRect)

private theorem mem_activeColumn {n k i : ℕ} (S : Triangle) (hki : k < i) (hi : i < n) :
    i ∈ activeColumn n k S ↔ lookup S i k ≠ zeroRect := by
  have hmem : i ∈ List.range' (k + 1) (n - (k + 1)) := by
    rw [List.mem_range']
    exact ⟨i - (k + 1), by omega, by omega⟩
  simp [activeColumn, hmem]

private def updatedEntry (S : Triangle) (k : ℕ) (reciprocal : DyadicInterval)
    (i : ℕ) : ℕ → DyadicComplexRect :=
  let row := S.getD i ∅
  let multiplier := (row.getD k zeroRect).mulReal reciprocal
  fun j =>
    let z := (row.getD j zeroRect).sub (multiplier.mul (lookup S j k).conj)
    if i = j then realDiagonal z else z

def step (n k : ℕ) (S : Triangle) : Triangle :=
  let active := activeColumn n k S
  let reciprocal := (lookup S k k).re.inv
  writeRows active (fun _ => active) (updatedEntry S k reciprocal) S

theorem lookup_step (n k : ℕ) (S : Triangle) {i j : ℕ}
    (hkj : k < j) (hji : j ≤ i) (hi : i < n) :
    lookup (step n k S) i j =
      if lookup S i k = zeroRect ∨ lookup S j k = zeroRect then lookup S i j
      else if i = j then
        realDiagonal (DyadicComplexRect.schurUpdate (lookup S i j) (lookup S i k)
          (lookup S j k) (lookup S k k).re)
      else DyadicComplexRect.schurUpdate (lookup S i j) (lookup S i k)
        (lookup S j k) (lookup S k k).re := by
  have hm := mem_activeColumn S (show k < i by omega) hi
  have hm' := mem_activeColumn S hkj (show j < n by omega)
  simp only [step, lookup_writeRows, hm, hm', hji, and_true]
  by_cases hI : lookup S i k = zeroRect <;> by_cases hJ : lookup S j k = zeroRect <;>
    simp [hI, hJ, updatedEntry, DyadicComplexRect.schurUpdate]
  rfl

theorem agrees_step {n k : ℕ} {S : Triangle} {T : LowerTriangle} (h : Agrees n k S T) :
    Agrees n (k + 1) (step n k S) (IntervalReplay.step n k T) := by
  intro i j hkj hji hi
  rw [lookup_step n k S hkj hji hi, IntervalReplay.lookup_step n k T hkj hji hi,
    h i j (by omega) hji hi, h i k le_rfl (by omega) hi,
    h j k le_rfl (by omega) (by omega), h k k le_rfl le_rfl (by omega)]

def replayFrom (n : ℕ) (k : ℕ) : ℕ → Triangle → Except ℕ (List DyadicInterval)
  | 0, _ => .ok []
  | fuel + 1, S =>
    let pivot := (lookup S k k).re
    if 0 < pivot.lo ∨ pivot.hi < 0 then
      (replayFrom n (k + 1) fuel (step n k S)).map (pivot :: ·)
    else .error k

def replay (n : ℕ) (S : Triangle) : Except ℕ (List DyadicInterval) :=
  replayFrom n 0 n S

theorem replayFrom_eq {n k fuel : ℕ} {S : Triangle} {T : LowerTriangle}
    (hlen : k + fuel = n) (h : Agrees n k S T) :
    replayFrom n k fuel S = IntervalReplay.replayFrom n k fuel T := by
  induction fuel generalizing k S T with
  | zero => rfl
  | succ fuel ih =>
    have hk : k < n := by omega
    simp only [replayFrom, IntervalReplay.replayFrom,
      h k k le_rfl le_rfl hk, ih (by omega) (agrees_step h)]

theorem replay_eq {n : ℕ} {S : Triangle} {T : LowerTriangle} (h : Agrees n 0 S T) :
    replay n S = IntervalReplay.replay n T :=
  replayFrom_eq (zero_add n) h

theorem replay_sound {n : ℕ} {S : Triangle} {T : LowerTriangle} {A : ℕ → ℕ → ℂ}
    {pivots : List DyadicInterval} (h : Agrees n 0 S T)
    (hA : Encloses n 0 T A) (hDiag : ∀ i, i < n → (A i i).im = 0)
    (hr : replay n S = .ok pivots) : ExactReplay n 0 A pivots :=
  IntervalReplay.replay_sound hA hDiag ((replay_eq h).symm.trans hr)

end IntervalReplay.Kernel
end PeriodicAcoustic.Class52
