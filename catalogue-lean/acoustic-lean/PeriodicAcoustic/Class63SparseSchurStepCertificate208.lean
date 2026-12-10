import PeriodicAcoustic.Class63ContinuationCache208

/-! Verify a one-pivot witness using executable lookup functions for the
old and new active entries. Only stored keys and possible fill pairs from
the pivot column need to be compared. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

def sparseSchurEntry208 (L : ℕ → ℕ → DyadicComplexRect) (k i j : ℕ) : DyadicComplexRect :=
  if L i k = zeroRect ∨ L j k = zeroRect then
    L i j
  else
    let z := schurUpdate (L i j) (L i k) (L j k) (L k k).re
    if i = j then realDiagonal z else z

theorem lookup_step208_eq_sparseSchurEntry (n k : ℕ) (S : LowerTriangle) {i j : ℕ}
    (hkj : k < j) (hji : j ≤ i) (hi : i < n) :
    lookup (step208 n k S) i j = sparseSchurEntry208 (lookup S) k i j := by
  rw [lookup_step208 n k S hkj hji hi]
  rfl

private def sparseSchurKeys (oldKeys newKeys : List (ℕ × ℕ)) (column : List ℕ) :
    List (ℕ × ℕ) :=
  oldKeys ++ newKeys ++ column.product column

/-- Check the pivot and every active value at a stored or fill key. -/
def checkSparseSchurStep208 (n k : ℕ) (old new : ℕ → ℕ → DyadicComplexRect)
    (p : DyadicInterval) (oldKeys newKeys : List (ℕ × ℕ)) (column : List ℕ) : Bool :=
  decide ((old k k).re = p ∧ (0 < p.lo ∨ p.hi < 0)) &&
    (sparseSchurKeys oldKeys newKeys column).all fun q =>
      decide (k < q.2 → q.2 ≤ q.1 → q.1 < n → new q.1 q.2 = sparseSchurEntry208 old k q.1 q.2)

theorem checkSparseSchurStep208_sound {n k : ℕ} {old new : ℕ → ℕ → DyadicComplexRect}
    {p : DyadicInterval} {oldKeys newKeys : List (ℕ × ℕ)} {column : List ℕ}
    (hOld : ∀ i j, k < j → j ≤ i → i < n → (i,j) ∉ oldKeys → old i j = zeroRect)
    (hNew : ∀ i j, k < j → j ≤ i → i < n → (i,j) ∉ newKeys → new i j = zeroRect)
    (hCol : ∀ i, k < i → i < n → i ∉ column → old i k = zeroRect)
    (hCheck : checkSparseSchurStep208 n k old new p oldKeys newKeys column = true) :
    ((old k k).re = p ∧ (0 < p.lo ∨ p.hi < 0)) ∧
      ∀ i j, k < j → j ≤ i → i < n → new i j = sparseSchurEntry208 old k i j := by
  rw [checkSparseSchurStep208,Bool.and_eq_true] at hCheck
  obtain ⟨hPivot,hEntries⟩ := hCheck
  refine ⟨of_decide_eq_true hPivot,?_⟩
  intro i j hk hji hi
  by_cases hKey : (i,j) ∈ sparseSchurKeys oldKeys newKeys column
  · exact of_decide_eq_true (List.all_eq_true.mp hEntries (i,j) hKey) hk hji hi
  · simp only [sparseSchurKeys,List.mem_append,not_or] at hKey
    have hOldZero := hOld i j hk hji hi hKey.1.1
    have hNewZero := hNew i j hk hji hi hKey.1.2
    have hZero : old i k = zeroRect ∨ old j k = zeroRect := by
      have hPair : (i,j) ∈ column.product column ↔ i ∈ column ∧ j ∈ column := List.mem_product
      have hNeither : ¬ (i ∈ column ∧ j ∈ column) := fun h => hKey.2 (hPair.mpr h)
      rcases not_and_or.mp hNeither with hI | hJ
      · exact Or.inl (hCol i (hk.trans_le hji) hi hI)
      · exact Or.inr (hCol j hk (hji.trans_lt hi) hJ)
    rw [sparseSchurEntry208,ite_eq_left hZero,hOldZero,hNewZero]

/-- A successful sparse witness replaces the computed state for the rest
of the replay. The lookup assumptions link the witness data to each map. -/
theorem replayFrom208_of_checkSparseSchurStep {n k fuel : ℕ} {S T : LowerTriangle}
    {old new : ℕ → ℕ → DyadicComplexRect} {p : DyadicInterval}
    {oldKeys newKeys : List (ℕ × ℕ)} {column : List ℕ}
    (hlen : k+1+fuel ≤ n)
    (hS : ∀ i j, k ≤ j → j ≤ i → i < n → lookup S i j = old i j)
    (hT : ∀ i j, k < j → j ≤ i → i < n → lookup T i j = new i j)
    (hOld : ∀ i j, k < j → j ≤ i → i < n → (i,j) ∉ oldKeys → old i j = zeroRect)
    (hNew : ∀ i j, k < j → j ≤ i → i < n → (i,j) ∉ newKeys → new i j = zeroRect)
    (hCol : ∀ i, k < i → i < n → i ∉ column → old i k = zeroRect)
    (hCheck : checkSparseSchurStep208 n k old new p oldKeys newKeys column = true) :
    replayFrom208 n k (fuel+1) S = (replayFrom208 n (k+1) fuel T).map (p :: ·) := by
  obtain ⟨hPivot,hValues⟩ := checkSparseSchurStep208_sound hOld hNew hCol hCheck
  have hk : k < n := by omega
  rw [replayFrom208,hS k k le_rfl le_rfl hk,hPivot.1,ite_eq_left hPivot.2]
  congr 1
  apply replayFrom208_eq_of_activeLookups hlen
  intro i j hkj hji hi
  have hkj' : k < j := hkj
  have hki : k ≤ i := hkj'.le.trans hji
  have hj : j < n := hji.trans_lt hi
  rw [lookup_step208_eq_sparseSchurEntry n k S hkj' hji hi,hT i j hkj' hji hi]
  unfold sparseSchurEntry208
  rw [hS i j hkj'.le hji hi,hS i k le_rfl hki hi,hS j k le_rfl hkj'.le hj,hS k k le_rfl le_rfl hk]
  exact (hValues i j hkj' hji hi).symm

end PeriodicAcoustic.Class63.Dyadic208
