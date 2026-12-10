import PeriodicAcoustic.PackedGramResidual

/-! Sparse factor columns may be packed once and reused in all residual rows. -/

open scoped BigOperators

namespace PeriodicAcoustic.GaussianGramResidual

variable {n m : ℕ}

/-- A sparse Gaussian column, with a slot for each listed coefficient. -/
abbrev SparseColumn (n : ℕ) := List (Fin n × (ℤ × ℤ))

private def sparseColumnComponent (component : ℤ × ℤ → ℤ) (col : SparseColumn n)
    (j : Fin n) : ℤ :=
  (col.map fun entry => if entry.1 = j then component entry.2 else 0).sum

/-- Repeated slots add, so no distinctness proof is needed for decoding. -/
def sparseColumnValue (col : SparseColumn n) (j : Fin n) : ℤ × ℤ :=
  (sparseColumnComponent Prod.fst col j, sparseColumnComponent Prod.snd col j)

private def sparseColumnPackComponent (B : ℤ) (component : ℤ × ℤ → ℤ)
    (col : SparseColumn n) : ℤ :=
  (col.map fun entry => component entry.2 * B^entry.1.val).sum

/-- Packing visits only the listed values, regardless of the ambient dimension. -/
def sparseColumnPack (B : ℤ) (col : SparseColumn n) : ℤ × ℤ :=
  (sparseColumnPackComponent B Prod.fst col, sparseColumnPackComponent B Prod.snd col)

private theorem sparseColumnPackComponent_eq (B : ℤ) (component : ℤ × ℤ → ℤ) (col : SparseColumn n) :
    signedHornerPackFin B (sparseColumnComponent component col) =
      sparseColumnPackComponent B component col := by
  rw [signedHornerPackFin_eq_sum]
  induction col with
  | nil => simp [sparseColumnComponent, sparseColumnPackComponent]
  | cons p ps ih =>
    simp only [sparseColumnComponent, sparseColumnPackComponent, List.map_cons, List.sum_cons,
      add_mul, Finset.sum_add_distrib] at ih ⊢
    rw [ih, Finset.sum_eq_single p.1]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

theorem sparseColumnPack_eq (B : ℤ) (col : SparseColumn n) :
    (signedHornerPackFin B (fun j => (sparseColumnValue col j).1),
      signedHornerPackFin B (fun j => (sparseColumnValue col j).2)) = sparseColumnPack B col :=
  Prod.ext (sparseColumnPackComponent_eq B Prod.fst col) (sparseColumnPackComponent_eq B Prod.snd col)

theorem sparseColumnValue_eq_zero_of_not_mem_indices (col : SparseColumn n) (j : Fin n)
    (hj : j ∉ col.map Prod.fst) : sparseColumnValue col j = (0, 0) := by
  have hne (entry : Fin n × (ℤ × ℤ)) (he : entry ∈ col) : entry.1 ≠ j := by
    intro h
    exact hj (List.mem_map.mpr ⟨entry, he, h⟩)
  apply Prod.ext <;> unfold sparseColumnValue sparseColumnComponent <;> dsimp <;>
    apply List.sum_eq_zero <;> intro x hx <;>
    obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hx <;> simp only [ite_eq_right (hne entry he)]

/-- Compute the residual using a packed matrix row, the active coefficients
of the factor row, and a shared table of packed factor columns. -/
def sharedColumnResidual (B D d : ℤ) (i : Fin n) (a : ℤ × ℤ)
    (active : Finset (Fin m)) (row cols : Fin m → ℤ × ℤ) : ℤ × ℤ :=
  (D^2*a.1 - (∑ k ∈ active, ((row k).1*(cols k).1 + (row k).2*(cols k).2)) - D^2*d*B^i.val,
   D^2*a.2 - (∑ k ∈ active, ((row k).2*(cols k).1 - (row k).1*(cols k).2)))

theorem sharedColumnResidual_eq_packed
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ)) (L : Matrix (Fin n) (Fin m) (ℤ × ℤ))
    (B D d : ℤ) (i : Fin n) (pa : ℤ × ℤ) (active : Finset (Fin m))
    (row cols : Fin m → ℤ × ℤ)
    (ha : (signedHornerPackFin B (fun j => (a i j).1), signedHornerPackFin B (fun j => (a i j).2)) = pa)
    (hrow : ∀ k ∈ active, L i k = row k)
    (hzero : ∀ k ∉ active, L i k = (0, 0))
    (hcols : ∀ k, (signedHornerPackFin B (fun j => (L j k).1),
      signedHornerPackFin B (fun j => (L j k).2)) = cols k) :
    (packedRealRow a L B D d i, packedImagRow a L B D i) =
      sharedColumnResidual B D d i pa active row cols := by
  have ha₁ := congrArg Prod.fst ha
  have ha₂ := congrArg Prod.snd ha
  have hcols₁ (k : Fin m) := congrArg Prod.fst (hcols k)
  have hcols₂ (k : Fin m) := congrArg Prod.snd (hcols k)
  dsimp only at ha₁ ha₂ hcols₁ hcols₂
  have hGRe : (∑ k, ((L i k).1*(cols k).1 + (L i k).2*(cols k).2)) =
      ∑ k ∈ active, ((row k).1*(cols k).1 + (row k).2*(cols k).2) := by
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun k _ hk => by simp [hzero k hk])]
    exact Finset.sum_congr rfl fun k hk => by rw [hrow k hk]
  have hGIm : (∑ k, ((L i k).2*(cols k).1 - (L i k).1*(cols k).2)) =
      ∑ k ∈ active, ((row k).2*(cols k).1 - (row k).1*(cols k).2) := by
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun k _ hk => by simp [hzero k hk])]
    exact Finset.sum_congr rfl fun k hk => by rw [hrow k hk]
  apply Prod.ext
  · simp only [packedRealRow, sharedColumnResidual, ha₁, hcols₁, hcols₂, hGRe]
  · simp only [packedImagRow, sharedColumnResidual, ha₂, hcols₁, hcols₂, hGIm]

/-- The decoder can use the cheap shared-column calculation once the packs
and the active row support have been checked. -/
theorem residualRowSize_eq_decode_shared_columns
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ)) (L : Matrix (Fin n) (Fin m) (ℤ × ℤ))
    (D d : ℤ) (i : Fin n) (pa : ℤ × ℤ) (active : Finset (Fin m)) (row cols : Fin m → ℤ × ℤ)
    (hm : m ≤ 1500) (hD0 : D ≠ 0) (hD : |D| ≤ (2 : ℤ)^22) (hd0 : 0 < d) (hd : d ≤ (2 : ℤ)^22)
    (ha : ∀ j, |(a i j).1| ≤ (2 : ℤ)^22 ∧ |(a i j).2| ≤ (2 : ℤ)^22)
    (hL : ∀ j k, |(L j k).1| ≤ (2 : ℤ)^26 ∧ |(L j k).2| ≤ (2 : ℤ)^26)
    (hpa : (signedHornerPackFin (2^71) (fun j => (a i j).1),
      signedHornerPackFin (2^71) (fun j => (a i j).2)) = pa)
    (hrow : ∀ k ∈ active, L i k = row k)
    (hzero : ∀ k ∉ active, L i k = (0, 0))
    (hcols : ∀ k, (signedHornerPackFin (2^71) (fun j => (L j k).1),
      signedHornerPackFin (2^71) (fun j => (L j k).2)) = cols k) :
    let p := sharedColumnResidual (2^71) D d i pa active row cols
    residualRowSize a L D d i = balancedPackedAbsSum (2^71) n p.1 + balancedPackedAbsSum (2^71) n p.2 := by
  have hp := sharedColumnResidual_eq_packed a L (2^71) D d i pa active row cols hpa hrow hzero hcols
  dsimp only
  rw [← hp]
  exact residualRowSize_eq_decode_packed a L D d i hm hD0 hD hd0 hd ha hL

end PeriodicAcoustic.GaussianGramResidual
