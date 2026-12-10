import PeriodicAcoustic.Class62PreliminaryLocalRows
import Batteries.Tactic.OpenPrivate

/-! Project each update of the original sparse array onto one weighted row.
The two directions of a placement contribute separately, also on a diagonal. -/

namespace PeriodicAcoustic.Class62

open private placeSymmetric forceStencils forceStencil forceRow
  from PeriodicAcoustic.Class62PreliminaryCertificate

private theorem preliminaryRow_foldl (L : List (ℕ × ℕ)) (x : Array ℕ) (s : ℕ) :
    L.foldl (fun a e => a+e.2*x.getD e.1 0) s =
      s + (L.map fun e => e.2*x.getD e.1 0).sum := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    obtain ⟨j,v⟩ := a
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem preliminaryProjection_modify (R : DetuningSparseRows) (x : Array ℕ)
    (i j k v : ℕ) (hi : i < R.size) :
    rowResponse (R.modify j ((k,v) :: ·)) x i =
      rowResponse R x i + (if j = i then v * x.getD k 0 else 0) := by
  by_cases h : j = i
  · subst j
    have hRow : (R.modify i ((k,v) :: ·)).getD i [] = (k,v) :: R.getD i [] := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_true,
        getElem?_pos R i hi, Option.map_some, Option.getD_some]
    simp only [rowResponse, hRow, ite_true, List.foldl_cons, zero_add,
      preliminaryRow_foldl, Nat.add_comm]
  · simp [rowResponse, Array.getD_eq_getD_getElem?, Array.getElem?_modify, h]

theorem preliminaryProjection_symmetric (R : DetuningSparseRows) (x : Array ℕ)
    (p a b : DetuningRow) (v : ℕ)
    (hi : preliminaryGrid.index p < R.size)
    (hp : preliminaryGrid.contains p = true)
    (ha : preliminaryGrid.contains a = true)
    (hb : preliminaryGrid.contains b = true) :
    rowResponse
        ((R.modify (preliminaryGrid.index a) ((preliminaryGrid.index b,v) :: ·)).modify
          (preliminaryGrid.index b) ((preliminaryGrid.index a,v) :: ·))
        x (preliminaryGrid.index p) =
      rowResponse R x (preliminaryGrid.index p) +
        preliminaryReadSymmetric (fun j => x.getD j 0) p a b v := by
  rw [preliminaryProjection_modify _ _ _ _ _ _ (by simpa only [Array.size_modify] using hi),
    preliminaryProjection_modify _ _ _ _ _ _ hi]
  unfold preliminaryReadSymmetric
  simp only [preliminaryGrid.index_inj_of_contains ha hp, preliminaryGrid.index_inj_of_contains hb hp]
  omega

/-- Preserve the number of rows through the original update, including omitted placements. -/
private theorem preliminaryProcedurePlace_size (R : DetuningSparseRows) (a b : DetuningRow) (v : ℕ) :
    (placeSymmetric
      preliminaryGrid a b v R).size = R.size := by
  unfold placeSymmetric
  split <;> simp

theorem preliminaryProcedurePlace_row (R : DetuningSparseRows) (x : Array ℕ)
    (p a b : DetuningRow) (v : ℕ)
    (hR : R.size = preliminaryGrid.size) (hp : preliminaryGrid.contains p = true) :
    rowResponse
      (placeSymmetric
        preliminaryGrid a b v R) x (preliminaryGrid.index p) =
      rowResponse R x (preliminaryGrid.index p) +
        (if preliminaryGrid.contains a && preliminaryGrid.contains b then
          preliminaryReadSymmetric (fun j => x.getD j 0) p a b v
        else 0) := by
  unfold placeSymmetric
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    apply preliminaryProjection_symmetric _ _ _ _ _ _ _ hp h.1 h.2
    rw [hR]
    exact preliminaryGrid.index_lt_size p hp
  · simp

private theorem preliminaryProcedureStencil_getD (a : Fin 6) :
    forceStencils.getD
      (a.val+2) [] =
    forceStencil
      ((a.val : ℤ)-3) := by
  unfold forceStencils
  have hi : a.val+2 < 10 := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  congr 1
  omega

private theorem preliminaryProcedureStencil_perm (a : Fin 6) :
    List.Perm ((forceStencil ((a.val : ℤ)-3)).map (fun (m,q,v) => ((m,-q),v)))
      (sharpenedLiteralLowForce a) := by
  rw [← List.isPerm_iff]
  fin_cases a <;> decide +kernel

private theorem preliminaryForceStencil_filterMap (S : List (ℤ × ℤ × ℕ)) (r : ℤ) :
    S.filterMap (fun (m,q,v) =>
      if preliminaryGrid.contains (m,r-q) then some ((m,r-q),v) else none) =
    (((S.map fun (m,q,v) => ((m,-q),v)).map (shiftLowForceData r)).filter
      fun a => preliminaryGrid.contains a.1) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    obtain ⟨m,q,v⟩ := a
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons, shiftLowForceData, ← sub_eq_add_neg]
    cases preliminaryGrid.contains (m,r-q) <;> simp [ih]

set_option maxHeartbeats 3000000 in
theorem preliminaryProcedureForceRow_perm (n r : ℤ) (hn : -3 ≤ n ∧ n ≤ 2) :
    List.Perm (forceRow preliminaryGrid (n,r)) (localForceData preliminaryGrid (n,r)) := by
  rw [← preliminaryCachedForce_eq]
  let a : Fin 6 := ⟨(n+3).toNat,by omega⟩
  have hIndex : (n+5).toNat = a.val+2 := by dsimp [a]; omega
  unfold forceRow
      preliminaryCachedForce
  dsimp only
  rw [hIndex, preliminaryProcedureStencil_getD, dite_eq_left hn]
  rw [preliminaryForceStencil_filterMap]
  exact ((preliminaryProcedureStencil_perm a).map (shiftLowForceData r)).filter
    (fun b => preliminaryGrid.contains b.1)

#print axioms preliminaryProjection_modify
#print axioms preliminaryProjection_symmetric
#print axioms preliminaryProcedurePlace_row
#print axioms preliminaryProcedureForceRow_perm

end PeriodicAcoustic.Class62
