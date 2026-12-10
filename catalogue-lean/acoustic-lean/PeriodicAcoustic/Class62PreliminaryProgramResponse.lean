import PeriodicAcoustic.Class62PreliminaryProgramFold
import PeriodicAcoustic.Class62LowOffsetRows

/-! Reading one row of the original array is a sum over its exact
placements, with the same boundary guards as the executable. -/

namespace PeriodicAcoustic.Class62

open private forceRow from PeriodicAcoustic.Class62PreliminaryCertificate
open private preliminaryProcedurePlace_size from PeriodicAcoustic.Class62PreliminaryProjection

def preliminaryReadPlacement (x : Array ℕ) (p : DetuningRow) (t : PreliminaryPlacement) : ℕ :=
  if preliminaryGrid.contains t.1 && preliminaryGrid.contains t.2.1 then
    preliminaryReadSymmetric (fun j => x.getD j 0) p t.1 t.2.1 t.2.2
  else 0

private theorem preliminaryPlacementFold_row (L : List PreliminaryPlacement)
    (R : DetuningSparseRows) (x : Array ℕ) (p : DetuningRow)
    (hR : R.size = preliminaryGrid.size) (hp : preliminaryGrid.contains p = true) :
    rowResponse (L.foldl (preliminaryPlace preliminaryGrid) R) x (preliminaryGrid.index p) =
      rowResponse R x (preliminaryGrid.index p) + (L.map (preliminaryReadPlacement x p)).sum := by
  induction L generalizing R with
  | nil => simp
  | cons t L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hs : (preliminaryPlace preliminaryGrid R t).size = preliminaryGrid.size :=
      (preliminaryProcedurePlace_size R t.1 t.2.1 t.2.2).trans hR
    rw [ih _ hs]
    unfold preliminaryPlace preliminaryReadPlacement
    rw [preliminaryProcedurePlace_row R x p t.1 t.2.1 t.2.2 hR hp, add_assoc]

theorem preliminaryRows_response_eq_placementSum (x : Array ℕ) (i : ℕ)
    (hi : i < preliminaryGrid.size) :
    rowResponse preliminaryRows x i =
      ((preliminaryProcedurePlacementsWith preliminaryGrid (forceRow preliminaryGrid)).map
        (preliminaryReadPlacement x (preliminaryGrid.row i))).sum := by
  rw [preliminaryRows_eq_placementFold]
  have hp := preliminaryGrid.row_contains i hi
  have h := preliminaryPlacementFold_row
    (preliminaryProcedurePlacementsWith preliminaryGrid (forceRow preliminaryGrid))
    (Array.replicate preliminaryGrid.size []) x (preliminaryGrid.row i) (by simp) hp
  rw [preliminaryGrid.index_row i] at h
  rw [h]
  simp [rowResponse, Array.getD_eq_getD_getElem?, hi]

theorem preliminaryLocalForce_bounds {p : DetuningRow} {a : DetuningRow × ℕ}
    (ha : a ∈ localForceData preliminaryGrid p) :
    preliminaryGrid.contains a.1 = true ∧ (a.1.2-p.2).natAbs ≤ 1 := by
  unfold localForceData at ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hi
  dsimp only at hj
  split at hj
  · rename_i h
    cases hj
    simp only [Bool.and_eq_true] at h
    exact ⟨h.2,forceInput_vertical_le_one p (i,j)⟩
  · contradiction

private theorem preliminaryProcedurePairs_perm (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) :
    List.Perm (preliminaryProcedurePairsWith preliminaryGrid (forceRow preliminaryGrid) n r)
      (preliminaryProcedurePairsWith preliminaryGrid (localForceData preliminaryGrid) n r) := by
  have hU := preliminaryProcedureForceRow_perm n r (by omega)
  have hV := preliminaryProcedureForceRow_perm (n-2) (r-1) (by omega)
  unfold preliminaryProcedurePairsWith
  dsimp only
  split
  · refine (hU.flatMap_right _).trans ?_
    generalize localForceData preliminaryGrid (n,r) = U
    induction U with
    | nil => rfl
    | cons u U ih =>
      simp only [List.flatMap_cons]
      exact (hV.map _).append ih
  · exact (hU.map _).append (hV.map _)

private theorem preliminaryCrossingExteriorRead
    (L : List (DetuningRow × ℕ)) (x : Array ℕ) (p b : DetuningRow) (coeff : ℕ → ℕ)
    (hL : ∀ u ∈ L, preliminaryGrid.contains u.1 = true) :
    ((L.map fun u => (u.1,b,coeff u.2)).map (preliminaryReadPlacement x p)).sum =
      if preliminaryGrid.contains b then
        (L.map fun u => preliminaryReadSymmetric (fun j => x.getD j 0) p u.1 b (coeff u.2)).sum
      else 0 := by
  rw [List.map_map]
  cases h : preliminaryGrid.contains b
  · simp [preliminaryReadPlacement, h, Function.comp_def]
  · simp only [ite_true]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    simp [preliminaryReadPlacement, h, hL u hu]

theorem preliminaryCrossingPlacementSum_eq_local (x : Array ℕ) (p : DetuningRow)
    (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) :
    ((preliminaryProcedurePairsWith preliminaryGrid (forceRow preliminaryGrid) n r).map
      (preliminaryReadPlacement x p)).sum =
      preliminaryCrossingRead (localForceData preliminaryGrid) (fun j => x.getD j 0) p n r := by
  rw [((preliminaryProcedurePairs_perm n r hn).map _).sum_nat]
  unfold preliminaryProcedurePairsWith preliminaryCrossingRead
  dsimp only
  split
  · rw [listSum_flatMap_low]
    have hMap (u : DetuningRow × ℕ) (hu : u ∈ localForceData preliminaryGrid (n,r)) :
        (((localForceData preliminaryGrid (n-2,r-1)).map (fun v =>
          (u.1,v.1,lowStripPlacement preliminaryGrid n r u.2 v.2))).map
            (preliminaryReadPlacement x p)).sum =
        ((localForceData preliminaryGrid (n-2,r-1)).map (fun v =>
          preliminaryReadSymmetric (fun j => x.getD j 0) p u.1 v.1
            (lowStripPlacement preliminaryGrid n r u.2 v.2))).sum := by
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v hv
      simp [preliminaryReadPlacement, (preliminaryLocalForce_bounds hu).1,
        (preliminaryLocalForce_bounds hv).1]
    rw [show (((localForceData preliminaryGrid (n,r)).flatMap fun u =>
      (localForceData preliminaryGrid (n-2,r-1)).map fun v =>
        preliminaryReadSymmetric (fun j => x.getD j 0) p u.1 v.1
          (lowStripPlacement preliminaryGrid n r u.2 v.2))).sum =
      ((localForceData preliminaryGrid (n,r)).map fun u =>
        ((localForceData preliminaryGrid (n-2,r-1)).map (fun v =>
          preliminaryReadSymmetric (fun j => x.getD j 0) p u.1 v.1
            (lowStripPlacement preliminaryGrid n r u.2 v.2))).sum).sum by
      simpa only [List.map_id_fun,id_eq] using
        listSum_flatMap_low (localForceData preliminaryGrid (n,r)) _ id]
    apply congrArg List.sum
    exact List.map_congr_left hMap
  · simp only [List.map_append, List.sum_append]
    rw [preliminaryCrossingExteriorRead _ _ _ _ _ (fun u hu => (preliminaryLocalForce_bounds hu).1),
      preliminaryCrossingExteriorRead _ _ _ _ _ (fun v hv => (preliminaryLocalForce_bounds hv).1)]

#print axioms preliminaryRows_response_eq_placementSum
#print axioms preliminaryCrossingPlacementSum_eq_local

end PeriodicAcoustic.Class62
