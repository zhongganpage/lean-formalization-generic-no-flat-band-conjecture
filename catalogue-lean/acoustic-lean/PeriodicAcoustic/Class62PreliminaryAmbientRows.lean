import PeriodicAcoustic.Class62PreliminaryAmbientMatrix
import PeriodicAcoustic.Class62FullLowPhysical
import PeriodicAcoustic.Class62FullLowRows

/-! Exact integer row sums for the ambient preliminary matrix. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class62

open private listSum_toList_low from PeriodicAcoustic.Class62FullLowPhysical
open private weightedLowPlacementRow from PeriodicAcoustic.Class62FullLowRows

def preliminaryDirectedCrossing (n r : ℤ) : List LowDirectedPlacement :=
  (preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r).flatMap
    (fun t => [t,(t.2.1,t.1,t.2.2)])

def preliminaryAmbientDirected (p : DetuningRow) : List LowDirectedPlacement :=
  (List.finRange 4).flatMap fun a =>
    (preliminaryLayerKeys p).toList.flatMap (preliminaryDirectedCrossing (highLaurentTop a))

theorem preliminaryCrossingNatEntry_eq_directed (n r : ℤ) (p q : DetuningRow) :
    lowPlacementEntry (preliminaryDirectedCrossing n r) p q =
      preliminaryCrossingNatEntry n r p q := by
  unfold lowPlacementEntry preliminaryDirectedCrossing preliminaryCrossingNatEntry
  rw [listSum_flatMap_low]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    @and_comm (t.2.1 = p) (t.1 = q)]

theorem preliminaryAmbientNatEntry_eq_directed (p q : DetuningRow) :
    preliminaryAmbientNatEntry p q = lowPlacementEntry (preliminaryAmbientDirected p) p q := by
  unfold preliminaryAmbientNatEntry lowPlacementEntry preliminaryAmbientDirected
  simp only [listSum_flatMap_low, listSum_finRange_low, listSum_toList_low]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro r _
  exact (preliminaryCrossingNatEntry_eq_directed _ _ _ _).symm

def preliminaryAmbientRead (w : DetuningRow → ℕ) (p : DetuningRow)
    (t : PreliminaryPlacement) : ℕ :=
  (if t.1 = p then t.2.2*w t.2.1 else 0) + (if t.2.1 = p then t.2.2*w t.1 else 0)

def preliminaryAmbientCrossingResponse (w : DetuningRow → ℕ) (p : DetuningRow)
    (n r : ℤ) : ℕ :=
  ((preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r).map
    (preliminaryAmbientRead w p)).sum

private theorem preliminaryAmbientCrossingResponse_eq_directed
    (w : DetuningRow → ℕ) (p : DetuningRow) (n r : ℤ) :
    ((preliminaryDirectedCrossing n r).map fun t => if t.1 = p then t.2.2*w t.2.1 else 0).sum =
      preliminaryAmbientCrossingResponse w p n r := by
  unfold preliminaryDirectedCrossing preliminaryAmbientCrossingResponse
  rw [listSum_flatMap_low]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [preliminaryAmbientRead, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]

theorem preliminaryAmbientEntry_weightedRow (w : DetuningRow → ℕ) (p : DetuningRow) :
    (∑' q, preliminaryAmbientEntry p q*(w q : ℝ)) =
      (((∑ a : Fin 4, ∑ r ∈ preliminaryLayerKeys p,
        preliminaryAmbientCrossingResponse w p (highLaurentTop a) r) : ℕ) : ℝ)/100000000 := by
  simp only [preliminaryAmbientEntry, preliminaryAmbientNatEntry_eq_directed]
  rw [weightedLowPlacementRow]
  apply congrArg (fun k : ℕ => (k : ℝ)/100000000)
  unfold preliminaryAmbientDirected
  simp only [listSum_flatMap_low, listSum_finRange_low, listSum_toList_low,
    preliminaryAmbientCrossingResponse_eq_directed]

theorem preliminaryAmbientCrossingResponse_zero_of_off_axial (w : DetuningRow → ℕ)
    (p : DetuningRow) (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) (hp : ¬ (-5 ≤ p.1 ∧ p.1 ≤ 4)) :
    preliminaryAmbientCrossingResponse w p n r = 0 := by
  unfold preliminaryAmbientCrossingResponse
  apply List.sum_eq_zero
  intro m hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  have h := preliminaryRawPair_bounds hn ht
  have hA : t.1 ≠ p := by intro hEq; exact hp (hEq ▸ h.leftAxial)
  have hB : t.2.1 ≠ p := by intro hEq; exact hp (hEq ▸ h.rightAxial)
  simp [preliminaryAmbientRead, hA,hB]

#print axioms preliminaryAmbientEntry_weightedRow
#print axioms preliminaryAmbientCrossingResponse_zero_of_off_axial

end PeriodicAcoustic.Class62
