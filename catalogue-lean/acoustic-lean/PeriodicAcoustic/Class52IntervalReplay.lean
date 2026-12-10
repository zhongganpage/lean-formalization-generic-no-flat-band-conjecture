import PeriodicAcoustic.Class52DyadicIntervals
import Std.Data.HashMap.Lemmas

/-! Sparse interval replay for the lower triangle of a Hermitian
elimination. A certified pivot permits a sound exact Schur step. -/

namespace PeriodicAcoustic.Class52

namespace IntervalReplay

def zeroRect : DyadicComplexRect := DyadicComplexRect.ofInts 0 0

abbrev LowerTriangle := Std.HashMap (ℕ × ℕ) DyadicComplexRect

def lookup (S : LowerTriangle) (i j : ℕ) : DyadicComplexRect := S.getD (i, j) zeroRect

private def put (S : LowerTriangle) (i j : ℕ) (z : DyadicComplexRect) : LowerTriangle :=
  if z = zeroRect then S.erase (i, j) else S.insert (i, j) z

private theorem lookup_put (S : LowerTriangle) (i j r c : ℕ) (z : DyadicComplexRect) :
    lookup (put S i j z) r c = if r = i ∧ c = j then z else lookup S r c := by
  by_cases hr : r = i
  · subst r
    by_cases hc : c = j
    · subst c
      by_cases hz : z = zeroRect <;> simp [put, lookup, hz]
    · by_cases hz : z = zeroRect <;>
        simp [put, lookup, hz, Std.HashMap.getD_erase, Std.HashMap.getD_insert, hc, Ne.symm hc]
  · by_cases hz : z = zeroRect <;>
      simp [put, lookup, hz, Std.HashMap.getD_erase, Std.HashMap.getD_insert, hr, Ne.symm hr]

private def writeRow (columns : List ℕ) (i : ℕ) (v : ℕ → DyadicComplexRect)
    (S : LowerTriangle) : LowerTriangle :=
  columns.foldl (fun acc j => put acc i j (v j)) S

private theorem lookup_writeRow (columns : List ℕ) (i : ℕ) (v : ℕ → DyadicComplexRect)
    (S : LowerTriangle) (r c : ℕ) :
    lookup (writeRow columns i v S) r c =
      if r = i ∧ c ∈ columns then v c else lookup S r c := by
  induction columns generalizing S with
  | nil => simp [writeRow]
  | cons j columns ih =>
    change lookup (writeRow columns i v (put S i j (v j))) r c = _
    rw [ih, lookup_put]
    by_cases hri : r = i <;> by_cases hc : c ∈ columns <;> by_cases hcj : c = j <;>
      simp [hri, hc, hcj]

private def writeRows (rows : List ℕ) (columns : ℕ → List ℕ) (v : ℕ → ℕ → DyadicComplexRect)
    (S : LowerTriangle) : LowerTriangle :=
  rows.foldl (fun acc i => writeRow ((columns i).filter (fun j => decide (j ≤ i))) i (v i) acc) S

private theorem lookup_writeRows (rows : List ℕ) (columns : ℕ → List ℕ)
    (v : ℕ → ℕ → DyadicComplexRect)
    (S : LowerTriangle) (r c : ℕ) :
    lookup (writeRows rows columns v S) r c =
      if r ∈ rows ∧ c ∈ columns r ∧ c ≤ r then v r c else lookup S r c := by
  induction rows generalizing S with
  | nil => simp [writeRows]
  | cons i rows ih =>
    change lookup (writeRows rows columns v
      (writeRow ((columns i).filter (fun j => decide (j ≤ i))) i (v i) S)) r c = _
    rw [ih, lookup_writeRow]
    by_cases hri : r = i
    · subst i
      by_cases hc : c ∈ columns r <;> by_cases hle : c ≤ r <;> simp [hc, hle]
    · simp [hri]

private def writeTriangle (rows columns : List ℕ) (v : ℕ → ℕ → DyadicComplexRect)
    (S : LowerTriangle) : LowerTriangle :=
  writeRows rows (fun _ => columns) v S

private theorem lookup_writeTriangle (rows columns : List ℕ) (v : ℕ → ℕ → DyadicComplexRect)
    (S : LowerTriangle) (r c : ℕ) :
    lookup (writeTriangle rows columns v S) r c =
      if r ∈ rows ∧ c ∈ columns ∧ c ≤ r then v r c else lookup S r c :=
  lookup_writeRows rows (fun _ => columns) v S r c

/-- Initialize only lower-triangular entries. An exactly zero rectangle
is omitted from the hash map. -/
def initializeLower (n : ℕ) (entry : ℕ → ℕ → DyadicComplexRect) : LowerTriangle :=
  writeTriangle (List.range n) (List.range n) entry ∅

theorem lookup_initialize (n : ℕ) (entry : ℕ → ℕ → DyadicComplexRect)
    {i j : ℕ} (hji : j ≤ i) (hi : i < n) :
    lookup (initializeLower n entry) i j = entry i j := by
  rw [initializeLower, lookup_writeTriangle, ite_eq_left]
  simp [hji, hi, lt_of_le_of_lt hji hi]

/-- Visit only the candidate columns supplied for each input row. -/
def initializeLowerCandidates (n : ℕ) (columns : ℕ → List ℕ) (entry : ℕ → ℕ → DyadicComplexRect) :
    LowerTriangle :=
  writeRows (List.range n) columns entry ∅

theorem lookup_initializeLowerCandidates (n : ℕ) (columns : ℕ → List ℕ)
    (entry : ℕ → ℕ → DyadicComplexRect) {i j : ℕ} (hji : j ≤ i) (hi : i < n) :
    lookup (initializeLowerCandidates n columns entry) i j =
      if j ∈ columns i then entry i j else zeroRect := by
  rw [initializeLowerCandidates, lookup_writeRows]
  simp only [List.mem_range.mpr hi, hji, and_true, true_and]
  rw [show lookup (∅ : LowerTriangle) i j = zeroRect from Std.HashMap.getD_empty]

/-- Keep the diagonal imaginary enclosure exactly zero, as in the
source replay. -/
def realDiagonal (z : DyadicComplexRect) : DyadicComplexRect :=
  ⟨z.re, DyadicInterval.ofInt 0⟩

theorem contains_realDiagonal {Z : DyadicComplexRect} {z : ℂ} (hZ : Z.Contains z)
    (hz : z.im = 0) : (realDiagonal Z).Contains z := by
  refine ⟨hZ.1, ?_⟩
  change (DyadicInterval.ofInt 0).Contains z.im
  rw [hz]
  simpa only [Int.cast_zero] using DyadicInterval.contains_ofInt 0

private def activeColumn (n k : ℕ) (S : LowerTriangle) : List ℕ :=
  (List.range' (k + 1) (n - (k + 1))).filter fun i => decide (lookup S i k ≠ zeroRect)

private theorem mem_activeColumn {n k i : ℕ} (S : LowerTriangle) (hk : k < n)
    (hki : k < i) (hi : i < n) :
    i ∈ activeColumn n k S ↔ lookup S i k ≠ zeroRect := by
  have hmem : i ∈ List.range' (k + 1) (n - (k + 1)) := by
    rw [List.mem_range']
    exact ⟨i - (k + 1), by omega, by omega⟩
  simp [activeColumn, hmem]

private def updatedEntry (S : LowerTriangle) (k : ℕ) (reciprocal : DyadicInterval)
    (i : ℕ) : ℕ → DyadicComplexRect :=
  let multiplier := (lookup S i k).mulReal reciprocal
  fun j =>
    let z := (lookup S i j).sub (multiplier.mul (lookup S j k).conj)
    if i = j then realDiagonal z else z

/-- Form the next sparse triangle. The pivot reciprocal is shared by
all rows and each row multiplier is formed once. -/
def step (n k : ℕ) (S : LowerTriangle) : LowerTriangle :=
  let active := activeColumn n k S
  let reciprocal := (lookup S k k).re.inv
  writeTriangle active active (updatedEntry S k reciprocal) S

theorem lookup_step (n k : ℕ) (S : LowerTriangle) {i j : ℕ}
    (hkj : k < j) (hji : j ≤ i) (hi : i < n) :
    lookup (step n k S) i j =
      if lookup S i k = zeroRect ∨ lookup S j k = zeroRect then lookup S i j
      else if i = j then
        realDiagonal (DyadicComplexRect.schurUpdate (lookup S i j) (lookup S i k)
          (lookup S j k) (lookup S k k).re)
      else DyadicComplexRect.schurUpdate (lookup S i j) (lookup S i k)
        (lookup S j k) (lookup S k k).re := by
  have hk : k < n := by omega
  have hm := mem_activeColumn S hk (show k < i by omega) hi
  have hm' := mem_activeColumn S hk hkj (show j < n by omega)
  simp only [step, lookup_writeTriangle, hm, hm', hji, and_true]
  by_cases hI : lookup S i k = zeroRect <;> by_cases hJ : lookup S j k = zeroRect <;>
    simp [hI, hJ, updatedEntry, DyadicComplexRect.schurUpdate]

/-- All active exact lower-triangular entries are enclosed. -/
def Encloses (n k : ℕ) (S : LowerTriangle) (A : ℕ → ℕ → ℂ) : Prop :=
  ∀ i j, k ≤ j → j ≤ i → i < n → (lookup S i j).Contains (A i j)

theorem encloses_initialize (n : ℕ) (entry : ℕ → ℕ → DyadicComplexRect) (A : ℕ → ℕ → ℂ)
    (h : ∀ i j, j ≤ i → i < n → (entry i j).Contains (A i j)) :
    Encloses n 0 (initializeLower n entry) A := by
  intro i j _ hji hi
  rw [lookup_initialize n entry hji hi]
  exact h i j hji hi

/-- The exact division-first Schur update after pivot k, expressed on
the unchanged index type so each active range can shrink. -/
noncomputable def exactStep (A : ℕ → ℕ → ℂ) (k i j : ℕ) : ℂ :=
  A i j - (A i k / ((A k k).re : ℂ)) * (starRingEnd ℂ (A j k))

theorem exactStep_diagonal_im (A : ℕ → ℕ → ℂ) (k i : ℕ) :
    (exactStep A k i i).im = (A i i).im := by
  simp only [exactStep, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem eq_zero_of_contains_zeroRect {z : ℂ} (h : zeroRect.Contains z) : z = 0 := by
  have hr := h.1
  have hi := h.2
  simp only [zeroRect, DyadicComplexRect.ofInts, DyadicInterval.Contains, DyadicInterval.ofInt,
    zero_mul, DyadicInterval.endpoint, Int.cast_zero, zero_div] at hr hi
  apply Complex.ext
  · exact le_antisymm hr.2 hr.1
  · exact le_antisymm hi.2 hi.1

/-- Each successful sparse step encloses the actual Schur remainder.
Skipping an exact zero interval deletes an exact zero update. -/
theorem encloses_step {n k : ℕ} {S : LowerTriangle} {A : ℕ → ℕ → ℂ}
    (hA : Encloses n k S A) (hDiag : ∀ i, k ≤ i → i < n → (A i i).im = 0) (hk : k < n)
    (hs : 0 < (lookup S k k).re.lo ∨ (lookup S k k).re.hi < 0) :
    Encloses n (k + 1) (step n k S) (exactStep A k) := by
  intro i j hkj hji hi
  have hk' : k < j := by omega
  have hj : j < n := by omega
  have hZ := hA i j (by omega) hji hi
  have ha := hA i k le_rfl (by omega) hi
  have hb := hA j k le_rfl (by omega) hj
  rw [lookup_step n k S hk' hji hi]
  split
  · rename_i hz
    rcases hz with hz | hz
    · rw [hz] at ha
      simpa [exactStep, eq_zero_of_contains_zeroRect ha] using hZ
    · rw [hz] at hb
      simpa [exactStep, eq_zero_of_contains_zeroRect hb] using hZ
  · have hupdate := DyadicComplexRect.contains_schurUpdate hZ ha hb (hA k k le_rfl le_rfl hk).1 hs
    split
    · rename_i hij
      subst j
      exact contains_realDiagonal hupdate ((exactStep_diagonal_im A k i).trans (hDiag i (by omega) hi))
    · exact hupdate

/-- A successful replay returns the pivots in their elimination order.
An error stores the first pivot index which was not separated from zero. -/
def replayFrom (n : ℕ) (k : ℕ) : ℕ → LowerTriangle → Except ℕ (List DyadicInterval)
  | 0, _ => .ok []
  | fuel + 1, S =>
    let pivot := (lookup S k k).re
    if 0 < pivot.lo ∨ pivot.hi < 0 then
      (replayFrom n (k + 1) fuel (step n k S)).map (pivot :: ·)
    else .error k

def replay (n : ℕ) (S : LowerTriangle) : Except ℕ (List DyadicInterval) := replayFrom n 0 n S

/-- The certified signs are the signs of the exact real pivots along
the exact division-first Schur sequence. -/
inductive ExactReplay (n : ℕ) : ℕ → (ℕ → ℕ → ℂ) → List DyadicInterval → Prop where
  | done {k A} (hk : n ≤ k) : ExactReplay n k A []
  | next {k A p tail} (hk : k < n) (hp : p.Contains (A k k).re)
      (hs : 0 < p.lo ∨ p.hi < 0) (ht : ExactReplay n (k + 1) (exactStep A k) tail) :
      ExactReplay n k A (p :: tail)

theorem replayFrom_sound {n k fuel : ℕ} {S : LowerTriangle} {A : ℕ → ℕ → ℂ}
    {pivots : List DyadicInterval} (hlen : k + fuel = n)
    (hA : Encloses n k S A) (hDiag : ∀ i, k ≤ i → i < n → (A i i).im = 0)
    (hr : replayFrom n k fuel S = .ok pivots) : ExactReplay n k A pivots := by
  induction fuel generalizing k S A pivots with
  | zero =>
    have hp : pivots = [] := by simpa [replayFrom] using hr.symm
    subst pivots
    exact .done (by omega)
  | succ fuel ih =>
    have hk : k < n := by omega
    let p := (lookup S k k).re
    by_cases hs : 0 < p.lo ∨ p.hi < 0
    · have hp := (hA k k le_rfl le_rfl hk).1
      have hsA := encloses_step hA hDiag hk hs
      have hDiag' (i : ℕ) (hi : k + 1 ≤ i) (hin : i < n) : (exactStep A k i i).im = 0 :=
        (exactStep_diagonal_im A k i).trans (hDiag i (by omega) hin)
      change (if 0 < p.lo ∨ p.hi < 0 then
        (replayFrom n (k + 1) fuel (step n k S)).map (p :: ·) else .error k) = _ at hr
      rw [ite_eq_left hs] at hr
      cases ht : replayFrom n (k + 1) fuel (step n k S) with
      | error i => simp [Except.map, ht] at hr
      | ok tail =>
        have hlist : p :: tail = pivots := by simpa [Except.map, ht] using hr
        subst pivots
        exact .next hk hp hs (ih (by omega) hsA hDiag' ht)
    · simp [replayFrom, show ¬(0 < (lookup S k k).re.lo ∨ (lookup S k k).re.hi < 0) from hs] at hr

theorem replay_sound {n : ℕ} {S : LowerTriangle} {A : ℕ → ℕ → ℂ}
    {pivots : List DyadicInterval} (hA : Encloses n 0 S A) (hDiag : ∀ i, i < n → (A i i).im = 0)
    (hr : replay n S = .ok pivots) : ExactReplay n 0 A pivots :=
  replayFrom_sound (zero_add n) hA (fun i _ => hDiag i) hr

def negativeCount (pivots : List DyadicInterval) : ℕ :=
  pivots.countP (fun p => decide (p.hi < 0))

def absPivotLowerTicks (p : DyadicInterval) : ℤ :=
  if 0 < p.lo then p.lo else -p.hi

theorem absPivotLowerTicks_le {p : DyadicInterval} {x : ℝ} (hx : p.Contains x)
    (hs : 0 < p.lo ∨ p.hi < 0) :
    DyadicInterval.endpoint (absPivotLowerTicks p) ≤ |x| := by
  by_cases h : 0 < p.lo
  · rw [absPivotLowerTicks, ite_eq_left h, abs_of_pos (DyadicInterval.pos_of_contains_of_lo_pos hx h)]
    exact hx.1
  · have hneg := DyadicInterval.neg_of_contains_of_hi_neg hx (hs.resolve_left h)
    rw [absPivotLowerTicks, ite_eq_right h, abs_of_neg hneg]
    simpa only [DyadicInterval.endpoint, Int.cast_neg, neg_div] using neg_le_neg hx.2

end IntervalReplay

end PeriodicAcoustic.Class52
