import PeriodicAcoustic.SharedGramColumns
import Mathlib.Data.List.Sort

/-! A row cache and a packed-column table are checked against one sparse factor. -/

open scoped BigOperators

namespace PeriodicAcoustic.GaussianGramResidual

open private sparseColumnComponent from PeriodicAcoustic.SharedGramColumns

variable {n m : ℕ}

abbrev SparseFactorEntry (n m : ℕ) := Fin n × Fin m × (ℤ × ℤ)

def sparseFactorRows (rows : Fin n → SparseColumn m) : List (SparseFactorEntry n m) :=
  (List.finRange n).flatMap fun i => (rows i).map fun e => (i, e.1, e.2)

def sparseFactorColumns (cols : Fin m → SparseColumn n) : List (SparseFactorEntry n m) :=
  (List.finRange m).flatMap fun k => (cols k).map fun e => (e.1, k, e.2)

def sparseFactorMatrix (cols : Fin m → SparseColumn n) : Matrix (Fin n) (Fin m) (ℤ × ℤ) :=
  fun i k => sparseColumnValue (cols k) i

private theorem sparseColumnValue_cons (p : Fin n × (ℤ × ℤ)) (ps : SparseColumn n) (j : Fin n) :
    sparseColumnValue (p :: ps) j = if p.1 = j then
      (p.2.1 + (sparseColumnValue ps j).1, p.2.2 + (sparseColumnValue ps j).2)
    else sparseColumnValue ps j := by
  unfold sparseColumnValue sparseColumnComponent
  simp only [List.map_cons, List.sum_cons]
  split_ifs <;> simp

theorem sparseColumnValue_of_mem_nodup (col : SparseColumn n) (hn : (col.map Prod.fst).Nodup)
    (p : Fin n × (ℤ × ℤ)) (hp : p ∈ col) : sparseColumnValue col p.1 = p.2 := by
  induction col with
  | nil => simp at hp
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [sparseColumnValue_cons]
    rcases List.mem_cons.mp hp with rfl | hm
    · rw [ite_eq_left rfl, sparseColumnValue_eq_zero_of_not_mem_indices _ _ hn.1]
      simp
    · have hne : q.1 ≠ p.1 := fun h => hn.1 (List.mem_map.mpr ⟨p, hm, h.symm⟩)
      rw [ite_eq_right hne]
      exact ih hn.2 hm

/-- Bound every factor coefficient by scanning only the stored sparse values. -/
theorem sparseFactorMatrix_entry_bounds_of_values (cols : Fin m → SparseColumn n) (C : ℤ) (hC : 0 ≤ C)
    (hn : ∀ k, ((cols k).map Prod.fst).Nodup)
    (hval : ∀ k p, p ∈ cols k → |p.2.1| ≤ C ∧ |p.2.2| ≤ C) (i : Fin n) (k : Fin m) :
    |(sparseFactorMatrix cols i k).1| ≤ C ∧ |(sparseFactorMatrix cols i k).2| ≤ C := by
  change |(sparseColumnValue (cols k) i).1| ≤ C ∧ |(sparseColumnValue (cols k) i).2| ≤ C
  by_cases hi : i ∈ (cols k).map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    rw [sparseColumnValue_of_mem_nodup _ (hn k) p hp]
    exact hval k p hp
  · rw [sparseColumnValue_eq_zero_of_not_mem_indices _ _ hi]
    simpa only [abs_zero] using And.intro hC hC

private def entryComponent (i : Fin n) (k : Fin m) (f : ℤ × ℤ → ℤ)
    (e : SparseFactorEntry n m) : ℤ :=
  if e.1 = i ∧ e.2.1 = k then f e.2.2 else 0

private theorem sum_map_flatMap {α β : Type*} (xs : List α) (g : α → List β) (f : β → ℤ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_entryComponent_rows (rows : Fin n → SparseColumn m) (i : Fin n) (k : Fin m)
    (f : ℤ × ℤ → ℤ) (hf : f = Prod.fst ∨ f = Prod.snd) :
    ((sparseFactorRows rows).map (entryComponent i k f)).sum = f (sparseColumnValue (rows i) k) := by
  rw [sparseFactorRows, sum_map_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  rw [Finset.sum_eq_single i]
  · rcases hf with rfl | rfl <;>
      change (List.map _ _).sum = (List.map _ _).sum <;>
      simp [List.map_map, entryComponent, Function.comp_def]
  · intro j _ hj
    simp [List.map_map, entryComponent, hj, Function.comp_def]
  · simp

private theorem sum_entryComponent_columns (cols : Fin m → SparseColumn n) (i : Fin n) (k : Fin m)
    (f : ℤ × ℤ → ℤ) (hf : f = Prod.fst ∨ f = Prod.snd) :
    ((sparseFactorColumns cols).map (entryComponent i k f)).sum = f (sparseColumnValue (cols k) i) := by
  rw [sparseFactorColumns, sum_map_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  rw [Finset.sum_eq_single k]
  · rcases hf with rfl | rfl <;>
      change (List.map _ _).sum = (List.map _ _).sum <;>
      simp [List.map_map, entryComponent, Function.comp_def]
  · intro j _ hj
    simp [List.map_map, entryComponent, hj, Function.comp_def]
  · simp

/-- The two sparse indexes describe a single matrix if their flattened
entries agree up to permutation. This checks only stored entries. -/
theorem sparseRowCache_eq_factor_of_perm (rows : Fin n → SparseColumn m) (cols : Fin m → SparseColumn n)
    (h : (sparseFactorRows rows).Perm (sparseFactorColumns cols)) (i : Fin n) (k : Fin m) :
    sparseColumnValue (rows i) k = sparseFactorMatrix cols i k := by
  apply Prod.ext
  · rw [← sum_entryComponent_rows rows i k Prod.fst (Or.inl rfl),
      show (sparseFactorMatrix cols i k).1 = (sparseColumnValue (cols k) i).1 from rfl,
      ← sum_entryComponent_columns cols i k Prod.fst (Or.inl rfl)]
    exact (h.map _).sum_eq
  · rw [← sum_entryComponent_rows rows i k Prod.snd (Or.inr rfl),
      show (sparseFactorMatrix cols i k).2 = (sparseColumnValue (cols k) i).2 from rfl,
      ← sum_entryComponent_columns cols i k Prod.snd (Or.inr rfl)]
    exact (h.map _).sum_eq

def sparseEntryOrder (e f : SparseFactorEntry n m) : Bool :=
  decide (e.1.val * m + e.2.1.val ≤ f.1.val * m + f.2.1.val)

theorem sparseRowCache_eq_factor_of_sorted (rows : Fin n → SparseColumn m) (cols : Fin m → SparseColumn n)
    (h : (sparseFactorRows rows).mergeSort sparseEntryOrder =
      (sparseFactorColumns cols).mergeSort sparseEntryOrder) (i : Fin n) (k : Fin m) :
    sparseColumnValue (rows i) k = sparseFactorMatrix cols i k := by
  apply sparseRowCache_eq_factor_of_perm rows cols _ i k
  have hh := List.mergeSort_perm (sparseFactorColumns cols) sparseEntryOrder
  rw [← h] at hh
  exact (List.mergeSort_perm (sparseFactorRows rows) sparseEntryOrder).symm.trans hh

def cachedActiveCols (row : SparseColumn m) : Finset (Fin m) := (row.map Prod.fst).toFinset

/-- With a row index and a column-pack cache both verified against the same
sparse factor, decoding evaluates the exact residual row sum. -/
theorem residualRowSize_eq_decode_sparse_cache
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ)) (rows : Fin n → SparseColumn m) (cols : Fin m → SparseColumn n)
    (D d : ℤ) (i : Fin n) (pa : ℤ × ℤ) (packs : Fin m → ℤ × ℤ)
    (hm : m ≤ 1500) (hD0 : D ≠ 0) (hD : |D| ≤ (2 : ℤ)^22) (hd0 : 0 < d) (hd : d ≤ (2 : ℤ)^22)
    (ha : ∀ j, |(a i j).1| ≤ (2 : ℤ)^22 ∧ |(a i j).2| ≤ (2 : ℤ)^22)
    (hL : ∀ j k, |(sparseFactorMatrix cols j k).1| ≤ (2 : ℤ)^26 ∧
      |(sparseFactorMatrix cols j k).2| ≤ (2 : ℤ)^26)
    (hpa : (signedHornerPackFin (2^71) (fun j => (a i j).1),
      signedHornerPackFin (2^71) (fun j => (a i j).2)) = pa)
    (hcache : (sparseFactorRows rows).mergeSort sparseEntryOrder =
      (sparseFactorColumns cols).mergeSort sparseEntryOrder)
    (hpacks : ∀ k, sparseColumnPack (2^71) (cols k) = packs k) :
    let p := sharedColumnResidual (2^71) D d i pa (cachedActiveCols (rows i))
      (sparseColumnValue (rows i)) packs
    residualRowSize a (sparseFactorMatrix cols) D d i =
      balancedPackedAbsSum (2^71) n p.1 + balancedPackedAbsSum (2^71) n p.2 := by
  apply residualRowSize_eq_decode_shared_columns a (sparseFactorMatrix cols) D d i
    pa (cachedActiveCols (rows i)) (sparseColumnValue (rows i)) packs hm hD0 hD hd0 hd ha hL hpa
  · exact fun k _ => (sparseRowCache_eq_factor_of_sorted rows cols hcache i k).symm
  · intro k hk
    rw [← sparseRowCache_eq_factor_of_sorted rows cols hcache i k]
    exact sparseColumnValue_eq_zero_of_not_mem_indices _ k (fun h => hk (List.mem_toFinset.mpr h))
  · exact fun k => (sparseColumnPack_eq _ (cols k)).trans (hpacks k)


end PeriodicAcoustic.GaussianGramResidual
