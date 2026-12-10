import PeriodicAcoustic.Class62LowForceTable
import PeriodicAcoustic.Class62PreliminaryStoredWitness

/-! The preliminary per-placement arithmetic with a bounded lookup for
each force entry and for each witness weight. -/

namespace PeriodicAcoustic.Class62

/-- The six checked zero-layer force stencils apply at any vertical
layer after discarding the entries outside the preliminary box. -/
def preliminaryCachedForce (n r : ℤ) : List (DetuningRow × ℕ) :=
  if hn : -3 ≤ n ∧ n ≤ 2 then
    ((sharpenedLiteralLowForce ⟨(n+3).toNat,by omega⟩).map (shiftLowForceData r)).filter
      (fun a => preliminaryGrid.contains a.1)
  else localForceData preliminaryGrid (n,r)

theorem preliminaryCachedForce_eq (n r : ℤ) :
    preliminaryCachedForce n r = localForceData preliminaryGrid (n,r) := by
  unfold preliminaryCachedForce
  split
  · rename_i hn
    rw [sharpenedLiteralLowForce_eq]
    rw [show (((n+3).toNat : ℕ) : ℤ)-3 = n by omega]
    have h0 (k : ForceOffset) : sharpenedGrid.contains (forceInput (n,0) k) = true := by
      have ha := forceInput_axial_mem_core (n,0) k hn
      have hv := forceInput_inside_widened_strip (n,0) k 0 (by simp)
      exact (sharpenedGrid.contains_eq_true_iff _).mpr ⟨ha.1,ha.2,hv.trans (by decide)⟩
    unfold localForceData
    rw [List.map_flatMap, List.filter_flatMap]
    apply congrArg (List.flatMap · (List.finRange 5))
    funext a
    rw [List.map_filterMap, List.filter_filterMap]
    apply congrArg (List.filterMap · (List.finRange 3))
    funext b
    have hGrid : forceInputGrid (n,r) (a,b) = forceInputGrid (n,0) (a,b) := rfl
    have hShift : forceInput (n,r) (a,b) =
        (shiftLowForceData r (forceInput (n,0) (a,b), forceInputGrid (n,0) (a,b))).1 :=
      forceInput_shiftZero (n,r) (a,b)
    simp only [h0, Bool.and_true, hGrid, hShift]
    by_cases hValue : forceInputGrid (n,0) (a,b) = 0
    · simp [hValue, Option.filter]
    · cases hContains : preliminaryGrid.contains
          (shiftLowForceData r (forceInput (n,0) (a,b), forceInputGrid (n,0) (a,b))).1 <;>
        simp [hValue, Option.filter, shiftLowForceData] <;> exact hContains
  · rfl

def preliminaryReadSymmetric (weight : ℕ → ℕ) (p a b : DetuningRow) (v : ℕ) : ℕ :=
  (if a = p then v * weight (preliminaryGrid.index b) else 0) +
    (if b = p then v * weight (preliminaryGrid.index a) else 0)

def preliminaryCrossingRead
    (force : DetuningRow → List (DetuningRow × ℕ)) (weight : ℕ → ℕ)
    (p : DetuningRow) (n r : ℤ) : ℕ :=
  let a := (n,r)
  let b := (n-2,r-1)
  let U := force a
  let V := force b
  if r.natAbs ≤ preliminaryGrid.strip ∧ (r-1).natAbs ≤ preliminaryGrid.strip then
    ((U.flatMap fun u => V.map fun v =>
      preliminaryReadSymmetric weight p u.1 v.1 (lowStripPlacement preliminaryGrid n r u.2 v.2))).sum
  else
    (if preliminaryGrid.contains b then
      (U.map fun u => preliminaryReadSymmetric weight p u.1 b (exteriorPlacement n r u.2)).sum
    else 0) +
    (if preliminaryGrid.contains a then
      (V.map fun v => preliminaryReadSymmetric weight p v.1 a (exteriorPlacement n r v.2)).sum
    else 0)

def preliminaryLocalRowResponseWith
    (force : DetuningRow → List (DetuningRow × ℕ)) (weight : ℕ → ℕ) (i : ℕ) : ℕ :=
  let p := preliminaryGrid.row i
  ((List.finRange 4).flatMap fun n =>
    [p.2-1,p.2,p.2+1,p.2+2].map
      (preliminaryCrossingRead force weight p (highLaurentTop n))).sum

def preliminaryLocalRowResponse (x : Array ℕ) (i : ℕ) : ℕ :=
  preliminaryLocalRowResponseWith (localForceData preliminaryGrid) (fun j => x.getD j 0) i

def preliminaryCachedRowResponse (i : ℕ) : ℕ :=
  preliminaryLocalRowResponseWith (fun p => preliminaryCachedForce p.1 p.2)
    preliminarySplitWeight i

theorem preliminaryCachedRowResponse_eq (i : ℕ) :
    preliminaryCachedRowResponse i = preliminaryLocalRowResponse preliminaryStoredWitness i := by
  unfold preliminaryCachedRowResponse preliminaryLocalRowResponse
  rw [show (fun p : DetuningRow => preliminaryCachedForce p.1 p.2) =
    localForceData preliminaryGrid from funext (fun p => preliminaryCachedForce_eq p.1 p.2)]
  rw [show preliminarySplitWeight = (fun j => preliminaryStoredWitness.getD j 0)
    from funext preliminarySplitWeight_eq_getD]

def preliminaryLocalRowBound (i : ℕ) : Prop :=
  10 * preliminaryLocalRowResponse preliminaryStoredWitness i ≤
    997555 * signedWeightMilli (preliminaryGrid.row i).1 * preliminaryStoredWitness.getD i 0

theorem preliminaryLocalRowBound_of_cached (i : ℕ)
    (h : 10 * preliminaryCachedRowResponse i ≤
      997555 * signedWeightMilli (preliminaryGrid.row i).1 * preliminarySplitWeight i) :
    preliminaryLocalRowBound i := by
  simpa only [preliminaryLocalRowBound, preliminaryCachedRowResponse_eq,
    preliminarySplitWeight_eq_getD] using h

#print axioms preliminaryCachedForce_eq
#print axioms preliminaryCachedRowResponse_eq
#print axioms preliminaryLocalRowBound_of_cached

end PeriodicAcoustic.Class62
