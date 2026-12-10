import PeriodicAcoustic.Class62PreliminaryProgramResponse

/-! The four local crossing layers give exactly the original executable
row response throughout the preliminary comparison interior. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class62

open private forceRow from PeriodicAcoustic.Class62PreliminaryCertificate

private theorem preliminarySum_flatMap {I : Type} (L : List I) (f : I → List ℕ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  simpa only [List.map_id_fun,id_eq] using listSum_flatMap_low L f id

private theorem preliminaryCrossingRead_zero (x : Array ℕ) (p : DetuningRow) (n r : ℤ)
    (hout : ¬ (r-2 ≤ p.2 ∧ p.2 ≤ r+1)) :
    preliminaryCrossingRead (localForceData preliminaryGrid) (fun j => x.getD j 0) p n r = 0 := by
  have hU (u : DetuningRow × ℕ) (hu : u ∈ localForceData preliminaryGrid (n,r)) : u.1 ≠ p := by
    intro he
    have hv := (preliminaryLocalForce_bounds hu).2
    rw [he] at hv
    dsimp only at hv
    omega
  have hV (v : DetuningRow × ℕ) (hv : v ∈ localForceData preliminaryGrid (n-2,r-1)) : v.1 ≠ p := by
    intro he
    have hz := (preliminaryLocalForce_bounds hv).2
    rw [he] at hz
    dsimp only at hz
    omega
  have ha : (n,r) ≠ p := by
    intro h
    have h' := congrArg Prod.snd h
    dsimp only at h'
    omega
  have hb : (n-2,r-1) ≠ p := by
    intro h
    have h' := congrArg Prod.snd h
    dsimp only at h'
    omega
  unfold preliminaryCrossingRead
  dsimp only
  split
  · rw [preliminarySum_flatMap]
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    simp [preliminaryReadSymmetric, hU u hu, hV v hv]
  · have hLeft : ((localForceData preliminaryGrid (n,r)).map fun u =>
        preliminaryReadSymmetric (fun j => x.getD j 0) p u.1 (n-2,r-1)
          (exteriorPlacement n r u.2)).sum = 0 := by
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      simp [preliminaryReadSymmetric, hU u hu, hb]
    have hRight : ((localForceData preliminaryGrid (n-2,r-1)).map fun v =>
        preliminaryReadSymmetric (fun j => x.getD j 0) p v.1 (n,r)
          (exteriorPlacement n r v.2)).sum = 0 := by
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      simp [preliminaryReadSymmetric, hV v hv, ha]
    simp only [hLeft,hRight,ite_self,add_zero]

private theorem preliminaryLayerSum_eq_local (x : Array ℕ) (p : DetuningRow) (n : ℤ)
    (hp : p.2.natAbs ≤ 31) :
    ((List.range 68).map (fun r : ℕ =>
      preliminaryCrossingRead (localForceData preliminaryGrid) (fun j => x.getD j 0)
        p n ((r : ℤ)-33))).sum =
      ([p.2-1,p.2,p.2+1,p.2+2].map (preliminaryCrossingRead (localForceData preliminaryGrid)
        (fun j => x.getD j 0) p n)).sum := by
  let f := preliminaryCrossingRead (localForceData preliminaryGrid) (fun j => x.getD j 0) p n
  let L : List ℤ := [p.2-1,p.2,p.2+1,p.2+2]
  let I := (List.range 68).toFinset
  let J := I.image (fun r : ℕ => (r : ℤ)-33)
  have hL : L.Nodup := by
    have h1 : p.2-1 ≠ p.2 := by omega
    have h2 : p.2-1 ≠ p.2+1 := by omega
    have h3 : p.2-1 ≠ p.2+2 := by omega
    have h4 : p.2 ≠ p.2+1 := by omega
    have h5 : p.2 ≠ p.2+2 := by omega
    have h6 : p.2+1 ≠ p.2+2 := by omega
    simp [L,h1,h2,h3,h4,h5,h6]
  have hMem (r : ℤ) : r ∈ L.toFinset ↔ r-2 ≤ p.2 ∧ p.2 ≤ r+1 := by
    simp only [L,List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false]
    omega
  have hSub : L.toFinset ⊆ J := by
    intro r hr
    obtain ⟨h1,h2⟩ := (hMem r).mp hr
    apply Finset.mem_image.mpr
    refine ⟨(r+33).toNat, ?_, by omega⟩
    simp only [I,List.mem_toFinset,List.mem_range]
    omega
  change ((List.range 68).map fun r : ℕ => f ((r : ℤ)-33)).sum = (L.map f).sum
  calc
    _ = ∑ a ∈ I, f ((a : ℤ)-33) := (List.sum_toFinset _ List.nodup_range).symm
    _ = ∑ r ∈ J, f r := by
      unfold J
      rw [Finset.sum_image]
      intro a _ b _ hab
      dsimp only at hab
      omega
    _ = ∑ r ∈ L.toFinset, f r := by
      symm
      apply Finset.sum_subset hSub
      intro r _ hOut
      exact preliminaryCrossingRead_zero x p n r (fun hr => hOut ((hMem r).mpr hr))
    _ = _ := List.sum_toFinset _ hL

theorem preliminaryRows_response_eq_local (x : Array ℕ) (i : ℕ) (hi : i < preliminaryGrid.size)
    (hr : (preliminaryGrid.row i).2.natAbs ≤ 31) :
    rowResponse preliminaryRows x i = preliminaryLocalRowResponse x i := by
  rw [preliminaryRows_response_eq_placementSum x i hi]
  unfold preliminaryProcedurePlacementsWith preliminaryLocalRowResponse preliminaryLocalRowResponseWith
  simp only [listSum_flatMap_low, preliminarySum_flatMap]
  have hAxes : (List.finRange 4).map Fin.val = List.range 4 := by decide +kernel
  rw [← hAxes, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  let p := preliminaryGrid.row i
  let n := (a.val : ℤ)-1
  trans ((List.range 68).map (fun r : ℕ =>
    preliminaryCrossingRead (localForceData preliminaryGrid) (fun j => x.getD j 0)
      p n ((r : ℤ)-33))).sum
  · apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    have ha := a.isLt
    exact preliminaryCrossingPlacementSum_eq_local x p n ((r : ℤ)-33) (by dsimp [n]; omega)
  · exact preliminaryLayerSum_eq_local x p n hr

theorem checkPreliminaryWitness_of_local (hRows : ∀ i : ℕ, i < preliminaryGrid.size →
    (preliminaryGrid.row i).2.natAbs ≤ 31 → preliminaryLocalRowBound i) :
    checkPreliminaryWitness preliminaryRows preliminaryStoredWitness = true := by
  simp only [checkPreliminaryWitness, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨preliminaryStoredWitness_size, Array.all_eq_true.mpr ?_⟩, List.all_eq_true.mpr ?_⟩
  · intro i hi
    have h := preliminaryStoredWitness_entry_lower i (by rwa [preliminaryStoredWitness_size] at hi)
    have hGet : preliminaryStoredWitness.getD i 0 = preliminaryStoredWitness[i] := by
      rw [Array.getD_eq_getD_getElem?,getElem?_pos preliminaryStoredWitness i hi,Option.getD_some]
    exact decide_eq_true (hGet ▸ h)
  · intro i hi
    have hs := List.mem_range.mp hi
    by_cases hr : (preliminaryGrid.row i).2.natAbs ≤ 31
    · rw [ite_eq_left hr, preliminaryRows_response_eq_local _ i hs hr]
      exact decide_eq_true (hRows i hs hr)
    · simp [hr]

#print axioms preliminaryRows_response_eq_local
#print axioms checkPreliminaryWitness_of_local

end PeriodicAcoustic.Class62
