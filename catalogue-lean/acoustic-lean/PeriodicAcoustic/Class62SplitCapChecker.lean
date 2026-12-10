import PeriodicAcoustic.Class62HighSquareCaps
import PeriodicAcoustic.Class62SplitWitness

/-! Use the checked short axial lookups for the sparse low and capped
high responses of the exact source witness. -/

namespace PeriodicAcoustic.Class62

def localLookupLowCrossingResponse (getWeight : ℕ → ℕ) (p : DetuningRow) (n r : ℤ) : ℕ :=
  if r.natAbs ≤ sharpenedGrid.strip ∧ (r-1).natAbs ≤ sharpenedGrid.strip then
    let U := localCachedLowForce n r
    let V := localCachedLowForce (n-2) (r-1)
    ((U.filter (fun a => decide (a.1 = p))).flatMap fun a =>
      V.map (fun b => lowStripPlacement sharpenedGrid n r a.2 b.2 * getWeight (sharpenedGrid.index b.1))).sum +
    ((V.filter (fun b => decide (b.1 = p))).flatMap fun b =>
      U.map (fun a => lowStripPlacement sharpenedGrid n r a.2 b.2 * getWeight (sharpenedGrid.index a.1))).sum
  else 0

theorem localLookupLowCrossingResponse_eq (x : Array ℕ) (getWeight : ℕ → ℕ)
    (h : ∀ i, getWeight i = x.getD i 0) (p : DetuningRow) (n r : ℤ) :
    localLookupLowCrossingResponse getWeight p n r = localCachedLowCrossingResponse x p n r := by
  simp only [localLookupLowCrossingResponse,localCachedLowCrossingResponse,h]

def localLookupLowRowResponse (getWeight : ℕ → ℕ) (i : ℕ) : ℕ :=
  let p := sharpenedGrid.row i
  if p.2.natAbs ≤ sharpenedGrid.strip+1 then
    ((List.finRange 4).flatMap fun n =>
      [p.2-1,p.2,p.2+1,p.2+2].map (localLookupLowCrossingResponse getWeight p (highLaurentTop n))).sum
  else 0

theorem localLookupLowRowResponse_eq (x : Array ℕ) (getWeight : ℕ → ℕ)
    (h : ∀ i, getWeight i = x.getD i 0) (i : ℕ) :
    localLookupLowRowResponse getWeight i = localCachedLowRowResponse x i := by
  have hCross : localLookupLowCrossingResponse getWeight = localCachedLowCrossingResponse x :=
    funext fun p => funext fun n => funext fun r =>
      localLookupLowCrossingResponse_eq x getWeight h p n r
  simp only [localLookupLowRowResponse,localCachedLowRowResponse,hCross]

def squareCappedHighLookupResponse (g : DetuningGrid) (getWeight : ℕ → ℕ)
    (v : ℤ) (groups : List HighStaticCappedGroup) : ℕ :=
  (groups.map fun t => t.2 * getWeight (g.index (translateHighKey v t.1.1).2.1)).sum

theorem squareCappedHighLookupResponse_eq (g : DetuningGrid) (x : Array ℕ) (getWeight : ℕ → ℕ)
    (h : ∀ i, getWeight i = x.getD i 0) (v : ℤ) (groups : List HighStaticCappedGroup) :
    squareCappedHighLookupResponse g getWeight v groups = squareCappedHighResponse g x v groups := by
  simp only [squareCappedHighLookupResponse,squareCappedHighResponse,h]

def checkSharpenedSplitSquareCaps (i : ℕ) (groups : List HighStaticCappedGroup) : Bool :=
  let p := sharpenedGrid.row i
  groups.all (fun t => decide (highStaticGroupCapValid sharpenedGrid.strip p.2 t)) &&
    decide (10*(localLookupLowRowResponse sharpenedSplitWeight i +
      squareCappedHighLookupResponse sharpenedGrid sharpenedSplitWeight p.2 groups) ≤
        989344*signedWeightMilli p.1*sharpenedSplitWeight i)

theorem checkSharpenedSplitSquareCaps_eq (i : ℕ) (groups : List HighStaticCappedGroup) :
    checkSharpenedSplitSquareCaps i groups =
      checkSharpenedSquareCaps sharpenedStoredWitness i groups := by
  simp only [checkSharpenedSplitSquareCaps,checkSharpenedSquareCaps,
    localLookupLowRowResponse_eq sharpenedStoredWitness sharpenedSplitWeight sharpenedSplitWeight_eq_getD,
    squareCappedHighLookupResponse_eq sharpenedGrid sharpenedStoredWitness sharpenedSplitWeight
      sharpenedSplitWeight_eq_getD,sharpenedSplitWeight_eq_getD]

theorem checkLocalSharpenedRow_of_splitSquareCaps (i : ℕ)
    (hAxial : i/sharpenedGrid.width < 10) (groups : List HighStaticCappedGroup)
    (hKeys : groups.map Prod.fst = highLocalGroupTable ⟨i/sharpenedGrid.width,hAxial⟩)
    (hCheck : checkSharpenedSplitSquareCaps i groups = true) :
    checkLocalSharpenedRow sharpenedStoredWitness i = true := by
  rw [← checkCachedSharpenedRow_eq]
  exact checkCachedSharpenedRow_of_squareCaps sharpenedStoredWitness i hAxial groups hKeys
    ((checkSharpenedSplitSquareCaps_eq i groups) ▸ hCheck)

private theorem highTableSlot_band (a : Fin 10)
    {group : HorizontalLaurentKey × List (ℤ × DetuningIntegerComplex)}
    (hg : group ∈ highLocalGroupTable a) {slot : ℤ × DetuningIntegerComplex}
    (hs : slot ∈ group.2) : -2 ≤ slot.1 ∧ slot.1 ≤ 1 := by
  rw [highLocalGroupTable_eq,highLocalStaticGroups] at hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  unfold highLocalStaticSlots at hs
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hs
  exact highSlot_output_offset_mem s

theorem localTableHighRowResponse_zero_on_inner (x : Array ℕ) (i : ℕ)
    (hAxial : i/sharpenedGrid.width < 10) (hInner : (sharpenedGrid.row i).2.natAbs ≤ 15) :
    localTableHighRowResponse sharpenedGrid x i = 0 := by
  unfold localTableHighRowResponse
  dsimp only
  rw [dite_eq_left hAxial]
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨group,hg,rfl⟩ := List.mem_map.mp hw
  let v := (sharpenedGrid.row i).2
  have hSum : (group.2.map (highLocalStaticInt sharpenedGrid.strip v)).sum = 0 := by
    apply List.sum_eq_zero
    intro u hu
    obtain ⟨slot,hs,rfl⟩ := List.mem_map.mp hu
    have hBand := highTableSlot_band ⟨i/sharpenedGrid.width,hAxial⟩ hg hs
    have hStrip : (v-slot.1).natAbs ≤ sharpenedGrid.strip ∧
        (v-slot.1-1).natAbs ≤ sharpenedGrid.strip := by
      change (v-slot.1).natAbs ≤ 17 ∧ (v-slot.1-1).natAbs ≤ 17
      change v.natAbs ≤ 15 at hInner
      omega
    exact ite_eq_left hStrip
  change highLocalStaticRounded sharpenedGrid.strip v group.2 * _ = 0
  simp [highLocalStaticRounded,hSum,detuningIntSquare,roundUpQuotient,ceilSqrt]

theorem checkLocalSharpenedRow_of_innerLowResponse (i : ℕ)
    (hAxial : i/sharpenedGrid.width < 10) (hInner : (sharpenedGrid.row i).2.natAbs ≤ 15)
    (hResponse : 10*localLookupLowRowResponse sharpenedSplitWeight i ≤
      989344*signedWeightMilli (sharpenedGrid.row i).1*sharpenedSplitWeight i) :
    checkLocalSharpenedRow sharpenedStoredWitness i = true := by
  rw [← checkCachedSharpenedRow_eq,checkCachedSharpenedRow,
    localTableHighRowResponse_zero_on_inner _ i hAxial hInner,add_zero]
  apply decide_eq_true
  simpa only [localLookupLowRowResponse_eq sharpenedStoredWitness sharpenedSplitWeight
    sharpenedSplitWeight_eq_getD,sharpenedSplitWeight_eq_getD] using hResponse

end PeriodicAcoustic.Class62

