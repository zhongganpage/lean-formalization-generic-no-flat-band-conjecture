import PeriodicAcoustic.Class62LowForceShift

/-! The six fixed axial force rows, with magnitude rounding computed
once and verified against the original definitions. -/

namespace PeriodicAcoustic.Class62

def sharpenedLiteralLowForce (n : Fin 6) : List (DetuningRow × ℕ) :=
  match n.val with
  | 0 => [((-1,1),1094314),((-2,1),859479),((-2,0),1289219),((-3,1),168500),((-3,0),15165000),((-3,-1),168500),((-4,0),2779944),((-4,-1),1853296),((-5,-1),5793359)]
  | 1 => [((0,1),697730),((-1,1),284788),((-1,0),427182),((-2,1),68500),((-2,0),6165000),((-2,-1),68500),((-3,0),1289219),((-3,-1),859479),((-4,-1),2895051)]
  | 2 => [((1,1),697730),((0,1),148000),((0,0),222000),((-1,1),18500),((-1,0),1665000),((-1,-1),18500),((-2,0),427182),((-2,-1),284788),((-3,-1),1094314)]
  | 3 => [((2,1),1094314),((1,1),284788),((1,0),427182),((0,1),18500),((0,0),1665000),((0,-1),18500),((-1,0),222000),((-1,-1),148000),((-2,-1),697730)]
  | 4 => [((3,1),2895051),((2,1),859479),((2,0),1289219),((1,1),68500),((1,0),6165000),((1,-1),68500),((0,0),427182),((0,-1),284788),((-1,-1),697730)]
  | 5 => [((4,1),5793359),((3,1),1853296),((3,0),2779944),((2,1),168500),((2,0),15165000),((2,-1),168500),((1,0),1289219),((1,-1),859479),((0,-1),1094314)]
  | _ => []

theorem sharpenedLiteralLowForce_eq (n : Fin 6) :
    sharpenedLiteralLowForce n = localForceData sharpenedGrid ((n.val : ℤ)-3,0) := by
  fin_cases n <;> decide +kernel

def localCachedLowForce (n r : ℤ) : List (DetuningRow × ℕ) :=
  if hn : -3 ≤ n ∧ n ≤ 2 then
    (sharpenedLiteralLowForce ⟨(n+3).toNat,by omega⟩).map (shiftLowForceData r)
  else localForceData sharpenedGrid (n,r)

private theorem forceInput_sharpened_contains_low (n r : ℤ) (hn : -3 ≤ n ∧ n ≤ 2)
    (hr : r.natAbs ≤ sharpenedGrid.strip) (k : ForceOffset) :
    sharpenedGrid.contains (forceInput (n,r) k) = true := by
  have ha := forceInput_axial_mem_core (n,r) k hn
  have hv := forceInput_inside_widened_strip (n,r) k sharpenedGrid.strip hr
  exact (sharpenedGrid.contains_eq_true_iff _).mpr ⟨ha.1,ha.2,hv.trans (by decide)⟩

theorem localCachedLowForce_eq (n r : ℤ) (hr : r.natAbs ≤ sharpenedGrid.strip) :
    localCachedLowForce n r = localForceData sharpenedGrid (n,r) := by
  unfold localCachedLowForce
  split
  · rename_i hn
    rw [sharpenedLiteralLowForce_eq]
    rw [show (((n+3).toNat : ℕ) : ℤ)-3 = n by omega]
    exact (localForceData_shiftZero n r
      (forceInput_sharpened_contains_low n r hn hr)
      (forceInput_sharpened_contains_low n 0 hn (by decide))).symm
  · rfl

def localCachedLowCrossingResponse (x : Array ℕ) (p : DetuningRow) (n r : ℤ) : ℕ :=
  if r.natAbs ≤ sharpenedGrid.strip ∧ (r-1).natAbs ≤ sharpenedGrid.strip then
    let U := localCachedLowForce n r
    let V := localCachedLowForce (n-2) (r-1)
    ((U.filter (fun a => decide (a.1 = p))).flatMap fun a =>
      V.map (fun b => lowStripPlacement sharpenedGrid n r a.2 b.2 * x.getD (sharpenedGrid.index b.1) 0)).sum +
    ((V.filter (fun b => decide (b.1 = p))).flatMap fun b =>
      U.map (fun a => lowStripPlacement sharpenedGrid n r a.2 b.2 * x.getD (sharpenedGrid.index a.1) 0)).sum
  else 0

theorem localCachedLowCrossingResponse_eq (x : Array ℕ) (p : DetuningRow) (n r : ℤ) :
    localCachedLowCrossingResponse x p n r = localLowCrossingResponse sharpenedGrid x p n r := by
  unfold localCachedLowCrossingResponse localLowCrossingResponse
  split
  · rename_i h
    simp only [localCachedLowForce_eq _ _ h.1,localCachedLowForce_eq _ _ h.2]
  · simp

def localCachedLowRowResponse (x : Array ℕ) (i : ℕ) : ℕ :=
  let p := sharpenedGrid.row i
  if p.2.natAbs ≤ sharpenedGrid.strip+1 then
    ((List.finRange 4).flatMap fun n =>
      [p.2-1,p.2,p.2+1,p.2+2].map (localCachedLowCrossingResponse x p (highLaurentTop n))).sum
  else 0

theorem localCachedLowRowResponse_eq (x : Array ℕ) (i : ℕ) :
    localCachedLowRowResponse x i = localLowRowResponse sharpenedGrid x i := by
  unfold localCachedLowRowResponse localLowRowResponse
  dsimp only
  split
  · apply congrArg List.sum
    apply congrArg (List.flatMap · (List.finRange 4))
    funext n
    apply List.map_congr_left
    intro r _
    exact localCachedLowCrossingResponse_eq _ _ _ _
  · rfl

end PeriodicAcoustic.Class62

