import PeriodicAcoustic.Class63PresetReplay208
import Mathlib.Order.Interval.Finset.Fin

/-! The first prescribed pivots of the 624-row lower and upper
comparisons. The computation checks only the rank and the diagonal. -/

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

noncomputable def liftSourceEnumeration (i : Fin 7) :
    Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i) :=
  Equiv.ofBijective (liftSourceLabelAt i) (liftSourceLabelAt_bijective i)

/-- Strict rank in the deterministic source sort, computed without
constructing or sorting the full ordered list. -/
def liftSourceRank (r : WindowRow) (I : FiniteLiftIndex r) : ℕ :=
  (Finset.univ.filter (fun J => liftPivotLE r J I ∧ J ≠ I)).card

private theorem liftSourceEnumeration_order_of_lt (i : Fin 7)
    {a b : Fin (windowRow i).liftSize} (hab : a < b) :
    liftPivotLE (windowRow i) (liftSourceEnumeration i a) (liftSourceEnumeration i b) := by
  let r := windowRow i
  have hs : (liftSourceLabels r).Pairwise (liftPivotLE r) :=
    Finset.pairwise_sort Finset.univ (liftPivotLE r)
  exact hs.rel_get_of_lt (show a.cast (liftSourceLabels_size i).symm <
      b.cast (liftSourceLabels_size i).symm from hab)

theorem liftSourceRank_eq (i : Fin 7) (I : FiniteLiftIndex (windowRow i)) :
    liftSourceRank (windowRow i) I = ((liftSourceEnumeration i).symm I).val := by
  let E := liftSourceEnumeration i
  let a := E.symm I
  have hA : E a = I := E.apply_symm_apply I
  have hCmp (j : Fin (windowRow i).liftSize) :
      liftPivotLE (windowRow i) (E j) I ∧ E j ≠ I ↔ j < a := by
    constructor
    · rintro ⟨hForward,hne⟩
      have hja : j ≠ a := fun h => hne ((congrArg E h).trans hA)
      by_contra! hba
      have hBack := liftSourceEnumeration_order_of_lt i (lt_of_le_of_ne hba hja.symm)
      change liftPivotLE (windowRow i) (E a) (E j) at hBack
      rw [hA] at hBack
      exact hne (Std.Antisymm.antisymm (E j) I hForward hBack)
    · intro hj
      have h := liftSourceEnumeration_order_of_lt i hj
      change liftPivotLE (windowRow i) (E j) (E a) at h
      rw [hA] at h
      exact ⟨h,fun hEq => (ne_of_lt hj) (E.injective (hEq.trans hA.symm))⟩
  have hF : (Finset.Iio a).map E.toEmbedding =
      Finset.univ.filter (fun J => liftPivotLE (windowRow i) J I ∧ J ≠ I) := by
    ext J
    simp only [Finset.mem_map,Finset.mem_Iio,Finset.mem_filter,Finset.mem_univ,true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (hCmp j).mpr hj
    · intro h
      have hJ : E (E.symm J) = J := E.apply_symm_apply J
      refine ⟨E.symm J,(hCmp _).mp ?_,hJ⟩
      rwa [hJ]
  have hCard := congrArg Finset.card hF
  simpa only [Finset.card_map,Fin.card_Iio,liftSourceRank,a,E] using hCard.symm

private def panelZeroFirstLabel : FiniteLiftIndex (windowRow 0) :=
  ((false,1),⟨![(-1 : ℤ),3],(mem_transverseDisk_iff 0 _).mpr (by
    norm_num [transverseEnergyQ,windowRow])⟩)

private def panelZeroFirstIndex : Fin (windowRow 0).liftSize :=
  ⟨0,by decide⟩

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1000000 in
private theorem panelZeroFirstLabel_rank : liftSourceRank (windowRow 0) panelZeroFirstLabel = 277 := by
  decide +kernel

private theorem panelZeroFirstIndex_ordinal :
    (presetPivotOrdinal 0 panelZeroFirstIndex).val = 277 := by
  decide +kernel

theorem panelZeroPresetFirstLabel :
    presetLiftLabel 0 panelZeroFirstIndex = panelZeroFirstLabel := by
  let E := liftSourceEnumeration 0
  have h := (liftSourceRank_eq 0 panelZeroFirstLabel).symm.trans panelZeroFirstLabel_rank
  have ha : presetPivotOrdinal 0 panelZeroFirstIndex = E.symm panelZeroFirstLabel :=
    Fin.ext (panelZeroFirstIndex_ordinal.trans h.symm)
  change E (presetPivotOrdinal 0 panelZeroFirstIndex) = _
  rw [ha,Equiv.apply_symm_apply]

def panelZeroPresetFirstDiagonal (upper : Bool) : ℚ :=
  if upper then 11667/107200 else -74093/107200

set_option maxRecDepth 3500 in
set_option maxHeartbeats 900000 in
theorem panelZeroPresetFirstDiagonal_eq (upper : Bool) :
    (sparseFiniteComparisonEntry (windowRow 0) upper panelZeroFirstLabel panelZeroFirstLabel).re =
      panelZeroPresetFirstDiagonal upper := by
  cases upper <;> decide +kernel

/-- Both actual source comparisons have an exact accepted first pivot
in the verified preset permutation. -/
theorem panelZeroPresetFirstReplay (upper : Bool) :
    let p := Dyadic208.enclose (panelZeroPresetFirstDiagonal upper)
    let S := cachedInitial208ByLabels 0 upper (presetLiftLabel 0)
    Dyadic208.replayFrom208 (windowRow 0).liftSize 0 1 S = .ok [p] ∧
      Dyadic208.separatedAt72 p ∧ (if upper then 0 < p.lo else p.hi < 0) := by
  intro p S
  have hA := cachedInitial208ByLabels_lookup_diagonal 0 upper (presetLiftLabel 0)
    panelZeroFirstIndex
  have hp : (lookup S 0 0).re = p := by
    change lookup S 0 0 = _ at hA
    rw [panelZeroPresetFirstLabel] at hA
    rw [hA]
    change Dyadic208.enclose (_ : ℚ) = _
    rw [panelZeroPresetFirstDiagonal_eq]
  have hs : 0 < p.lo ∨ p.hi < 0 := by
    cases upper <;> decide +kernel
  refine ⟨?_,?_⟩
  · rw [Dyadic208.replayFrom208,hp,ite_eq_left hs]
    rfl
  · cases upper <;> decide +kernel

end PeriodicAcoustic.Class63
