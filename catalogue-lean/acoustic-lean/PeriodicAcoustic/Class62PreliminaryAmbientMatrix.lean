import PeriodicAcoustic.Class62PreliminaryAmbientPlacementBounds

/-! The preliminary rounded pair matrix on the full lattice. Every row
is a finite sum over the four possible upper crossing layers. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class62

def preliminaryLayerKeys (p : DetuningRow) : Finset ℤ :=
  [p.2-1,p.2,p.2+1,p.2+2].toFinset

theorem mem_preliminaryLayerKeys (p : DetuningRow) (r : ℤ) :
    r ∈ preliminaryLayerKeys p ↔ r-2 ≤ p.2 ∧ p.2 ≤ r+1 := by
  simp only [preliminaryLayerKeys,List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false]
  omega

def preliminaryCrossingNatEntry (n r : ℤ) (p q : DetuningRow) : ℕ :=
  ((preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r).map fun t =>
    (if t.1 = p ∧ t.2.1 = q then t.2.2 else 0) +
      (if t.1 = q ∧ t.2.1 = p then t.2.2 else 0)).sum

theorem preliminaryCrossingNatEntry_symm (n r : ℤ) (p q : DetuningRow) :
    preliminaryCrossingNatEntry n r p q = preliminaryCrossingNatEntry n r q p := by
  unfold preliminaryCrossingNatEntry
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact Nat.add_comm _ _

theorem preliminaryCrossingNatEntry_zero_of_outside (n r : ℤ) (p q : DetuningRow)
    (hn : -1 ≤ n ∧ n ≤ 2) (hr : r ∉ preliminaryLayerKeys p) :
    preliminaryCrossingNatEntry n r p q = 0 := by
  unfold preliminaryCrossingNatEntry
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  have h := preliminaryRawPair_bounds hn ht
  have hLeft : t.1 ≠ p := by
    intro he
    apply hr
    rw [mem_preliminaryLayerKeys, ← he]
    exact h.leftLayer
  have hRight : t.2.1 ≠ p := by
    intro he
    apply hr
    rw [mem_preliminaryLayerKeys, ← he]
    exact h.rightLayer
  simp [hLeft,hRight]

def preliminaryAmbientNatEntry (p q : DetuningRow) : ℕ :=
  ∑ a : Fin 4, ∑ r ∈ preliminaryLayerKeys p,
    preliminaryCrossingNatEntry (highLaurentTop a) r p q

def preliminaryAmbientEntry (p q : DetuningRow) : ℝ :=
  (preliminaryAmbientNatEntry p q : ℝ) / 100000000

theorem preliminaryAmbientEntry_nonneg (p q : DetuningRow) : 0 ≤ preliminaryAmbientEntry p q := by
  unfold preliminaryAmbientEntry
  positivity

theorem preliminaryAmbientEntry_symm (p q : DetuningRow) :
    preliminaryAmbientEntry p q = preliminaryAmbientEntry q p := by
  unfold preliminaryAmbientEntry preliminaryAmbientNatEntry
  apply congrArg (fun z : ℕ => (z : ℝ) / 100000000)
  apply Finset.sum_congr rfl
  intro a _
  let n := highLaurentTop a
  let P := preliminaryLayerKeys p
  let Q := preliminaryLayerKeys q
  have hN : -1 ≤ n ∧ n ≤ 2 := highLaurentTop_mem a
  change (∑ r ∈ P, preliminaryCrossingNatEntry n r p q) =
    ∑ r ∈ Q, preliminaryCrossingNatEntry n r q p
  calc
    _ = ∑ r ∈ P ∩ Q, preliminaryCrossingNatEntry n r p q := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro r hr hOut
      rw [preliminaryCrossingNatEntry_symm]
      exact preliminaryCrossingNatEntry_zero_of_outside n r q p hN
        (fun h => hOut (Finset.mem_inter.mpr ⟨hr,h⟩))
    _ = ∑ r ∈ P ∩ Q, preliminaryCrossingNatEntry n r q p := by
      apply Finset.sum_congr rfl
      intro r _
      exact preliminaryCrossingNatEntry_symm n r p q
    _ = _ := by
      refine Finset.sum_subset Finset.inter_subset_right ?_
      intro r hr hOut
      rw [preliminaryCrossingNatEntry_symm]
      exact preliminaryCrossingNatEntry_zero_of_outside n r p q hN
        (fun h => hOut (Finset.mem_inter.mpr ⟨h,hr⟩))

theorem preliminaryAmbientEntry_row_finite (p : DetuningRow) :
    Function.HasFiniteSupport (preliminaryAmbientEntry p) := by
  classical
  let pairRows (a : Fin 4) (r : ℤ) :=
    (preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData
      (highLaurentTop a) r).toFinset.biUnion (fun t => ({t.1,t.2.1} : Finset DetuningRow))
  let S := (Finset.univ : Finset (Fin 4)).biUnion
    (fun a => (preliminaryLayerKeys p).biUnion (pairRows a))
  apply S.finite_toSet.subset
  intro q hq
  by_contra hOut
  apply hq
  unfold preliminaryAmbientEntry preliminaryAmbientNatEntry
  have hSum :
      (∑ a : Fin 4, ∑ r ∈ preliminaryLayerKeys p, preliminaryCrossingNatEntry (highLaurentTop a) r p q)
        = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro r hr
    unfold preliminaryCrossingNatEntry
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have hNot : q ∉ ({t.1,t.2.1} : Finset DetuningRow) := by
      intro hIn
      apply hOut
      exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr
        ⟨r,hr,Finset.mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,hIn⟩⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
    simp [Ne.symm hNot.1, Ne.symm hNot.2]
  rw [hSum]
  norm_num

theorem preliminaryAmbientEntry_row_summable (w : DetuningRow → ℝ) (p : DetuningRow) :
    Summable (fun q => preliminaryAmbientEntry p q*w q) :=
  summable_of_hasFiniteSupport ((preliminaryAmbientEntry_row_finite p).subset
    (fun q h hz => h (by simp [hz])))

#print axioms preliminaryAmbientEntry_symm
#print axioms preliminaryAmbientEntry_row_finite
#print axioms preliminaryAmbientEntry_row_summable

end PeriodicAcoustic.Class62
