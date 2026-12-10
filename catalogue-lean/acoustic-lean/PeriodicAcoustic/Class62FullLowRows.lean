import PeriodicAcoustic.Class62FullLowMatrix
import PeriodicAcoustic.Class62GlobalWitness
import PeriodicAcoustic.Class62LowOffsetRows

/-! The literal rounded low row is exactly the local integer action
after all physically inactive vertical layers are discarded. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class62

private theorem weightedLowPlacementRow (L : List LowDirectedPlacement) (p : DetuningRow)
    (x : DetuningRow → ℕ) :
    (∑' q : DetuningRow, ((lowPlacementEntry L p q : ℕ) : ℝ)/100000000*(x q : ℝ)) =
      (((L.map fun t => if t.1 = p then t.2.2*x t.2.1 else 0).sum : ℕ) : ℝ)/100000000 := by
  classical
  let S := (L.map (fun t => t.2.1)).toFinset
  have hOff (q : DetuningRow) (hq : q ∉ S) :
      ((lowPlacementEntry L p q : ℕ) : ℝ)/100000000*(x q : ℝ) = 0 := by
    have hEntry : lowPlacementEntry L p q = 0 := by
      unfold lowPlacementEntry
      apply List.sum_eq_zero
      intro k hk
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
      exact ite_eq_right (fun h => hq (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,h.2⟩)))
    simp [hEntry]
  rw [tsum_eq_sum hOff]
  have hp (q : DetuningRow) : ((lowPlacementEntry L p q : ℕ) : ℝ)/100000000*(x q : ℝ) =
      ((lowPlacementEntry L p q*x q : ℕ) : ℝ)/100000000 := by push_cast; ring
  simp_rw [hp,← Finset.sum_div,← Nat.cast_sum]
  apply congrArg (fun m : ℕ => (m : ℝ)/100000000)
  have hSum (L : List LowDirectedPlacement) :
      (∑ q ∈ S, lowPlacementEntry L p q*x q) =
        (L.map fun t => ∑ q ∈ S, (if t.1 = p ∧ t.2.1 = q then t.2.2 else 0)*x q).sum := by
    induction L with
    | nil => simp [lowPlacementEntry]
    | cons a L ih =>
        simp only [lowPlacementEntry,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib] at ih ⊢
        rw [ih]
  rw [hSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hMem : t.2.1 ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
  rw [Finset.sum_eq_single_of_mem t.2.1 hMem]
  · by_cases h : t.1 = p <;> simp [h]
  · intro q _ hq
    have hn : ¬ (t.1 = p ∧ t.2.1 = q) := fun h => hq h.2.symm
    simp [hn]

private theorem localForceData_contains {p : DetuningRow} {a : DetuningRow × ℕ}
    (ha : a ∈ localForceData sharpenedGrid p) :
    sharpenedGrid.contains a.1 = true ∧ (a.1.2-p.2).natAbs ≤ 1 := by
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

theorem sharpenedLowPlacement_bounds {n r : ℤ} {a : LowDirectedPlacement}
    (ha : a ∈ lowCrossingPlacements sharpenedGrid n r) :
    sharpenedGrid.contains a.1 = true ∧ sharpenedGrid.contains a.2.1 = true ∧
      a.1.2.natAbs ≤ sharpenedGrid.strip+1 ∧ r-2 ≤ a.1.2 ∧ a.1.2 ≤ r+1 := by
  unfold lowCrossingPlacements at ha
  split at ha
  · rename_i h
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨v,hv,ha⟩ := List.mem_flatMap.mp ha
    have hU := localForceData_contains hu
    have hV := localForceData_contains hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨hU.1,hV.1,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
    · exact ⟨hV.1,hU.1,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
  · simp at ha

private theorem sharpenedLowPlacement_read_eq (p : DetuningRow) (n r : ℤ) :
    ((lowCrossingPlacements sharpenedGrid n r).map fun t =>
      if t.1 = p then t.2.2*sharpenedGlobalWitness t.2.1 else 0).sum =
      localLowCrossingResponse sharpenedGrid sharpenedStoredWitness p n r := by
  rw [← lowCrossingPlacements_read_eq_localLowCrossingResponse]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  unfold lowReadPlacement
  rw [sharpenedGlobalWitness_inside _ (sharpenedLowPlacement_bounds ht).2.1]

private theorem lowCrossingResponse_zero_of_outside (p : DetuningRow) (n r : ℤ)
    (h : ¬ (p.2.natAbs ≤ sharpenedGrid.strip+1 ∧ r-2 ≤ p.2 ∧ p.2 ≤ r+1)) :
    localLowCrossingResponse sharpenedGrid sharpenedStoredWitness p n r = 0 := by
  rw [← sharpenedLowPlacement_read_eq]
  apply List.sum_eq_zero
  intro m hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  apply ite_eq_right
  intro he
  have hB := (sharpenedLowPlacement_bounds ht).2.2
  rw [he] at hB
  exact h hB

theorem roundedLowEntry_row_eq_localLayers (p : DetuningRow) :
    (∑' q, roundedLowEntry sharpenedGrid p q*(sharpenedGlobalWitness q : ℝ)) =
      (((∑ n : Fin 4, ∑ r ∈ insideVerticalLayers sharpenedGrid.strip,
        localLowCrossingResponse sharpenedGrid sharpenedStoredWitness p (highLaurentTop n) r : ℕ)) : ℝ)/
        100000000 := by
  unfold roundedLowEntry
  rw [weightedLowPlacementRow]
  apply congrArg (fun m : ℕ => (m : ℝ)/100000000)
  unfold allLowPlacements
  simp only [listSum_flatMap_low,listSum_finRange_low,sharpenedLowPlacement_read_eq]
  apply Finset.sum_congr rfl
  intro n _
  classical
  rw [← List.sum_toFinset _ (insideVerticalLayers sharpenedGrid.strip).nodup_toList,
    Finset.toList_toFinset]

theorem roundedLowEntry_row_zero_of_outside (p : DetuningRow)
    (h : sharpenedGrid.strip+1 < p.2.natAbs) :
    (∑' q, roundedLowEntry sharpenedGrid p q*(sharpenedGlobalWitness q : ℝ)) = 0 := by
  rw [roundedLowEntry_row_eq_localLayers]
  have hZ : (∑ n : Fin 4, ∑ r ∈ insideVerticalLayers sharpenedGrid.strip,
        localLowCrossingResponse sharpenedGrid sharpenedStoredWitness p (highLaurentTop n) r : ℕ) = 0 := by
    apply Finset.sum_eq_zero
    intro n _
    apply Finset.sum_eq_zero
    intro r _
    exact lowCrossingResponse_zero_of_outside p _ r (fun h' => not_lt_of_ge h'.1 h)
  rw [hZ,Nat.cast_zero,zero_div]

private theorem sum_flatMap_low_plain {ι : Type*} (L : List ι) (g : ι → List ℕ) :
    (L.flatMap g).sum = (L.map fun a => (g a).sum).sum := by
  simpa only [List.map_id_fun,id_eq] using listSum_flatMap_low L g id

theorem roundedLowEntry_interior_row_eq_local (p : DetuningRow)
    (hp : sharpenedGrid.contains p = true) :
    (∑' q, roundedLowEntry sharpenedGrid p q*(sharpenedGlobalWitness q : ℝ)) =
      (localLowRowResponse sharpenedGrid sharpenedStoredWitness (sharpenedGrid.index p) : ℝ)/100000000 := by
  by_cases h : p.2.natAbs ≤ sharpenedGrid.strip+1
  · rw [roundedLowEntry_row_eq_localLayers]
    apply congrArg (fun m : ℕ => (m : ℝ)/100000000)
    unfold localLowRowResponse
    rw [sharpenedGrid.row_index _ hp,ite_eq_left h]
    let J := insideVerticalLayers sharpenedGrid.strip
    let L : List ℤ := [p.2-1,p.2,p.2+1,p.2+2]
    let K := L.toFinset
    have hList : L.Nodup := by
      unfold L
      have h1 : p.2-1 ≠ p.2 := by omega
      have h2 : p.2-1 ≠ p.2+1 := by omega
      have h3 : p.2-1 ≠ p.2+2 := by omega
      have h4 : p.2 ≠ p.2+1 := by omega
      have h5 : p.2 ≠ p.2+2 := by omega
      have h6 : p.2+1 ≠ p.2+2 := by omega
      simp [h1,h2,h3,h4,h5,h6]
    have hKey (r : ℤ) (hr : r-2 ≤ p.2 ∧ p.2 ≤ r+1) : r ∈ K := by
      simp only [K,L,List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false]
      omega
    have hBlocks : ((List.finRange 4).flatMap fun n =>
        L.map (localLowCrossingResponse sharpenedGrid sharpenedStoredWitness p (highLaurentTop n))).sum =
        ∑ n : Fin 4, ∑ r ∈ K,
          localLowCrossingResponse sharpenedGrid sharpenedStoredWitness p (highLaurentTop n) r := by
      rw [sum_flatMap_low_plain,listSum_finRange_low]
      apply Finset.sum_congr rfl
      intro n _
      exact (List.sum_toFinset _ hList).symm
    change _ = ((List.finRange 4).flatMap fun n =>
      L.map (localLowCrossingResponse sharpenedGrid sharpenedStoredWitness p (highLaurentTop n))).sum
    rw [hBlocks]
    apply Finset.sum_congr rfl
    intro n _
    let F := localLowCrossingResponse sharpenedGrid sharpenedStoredWitness p (highLaurentTop n)
    change (∑ r ∈ J, F r) = ∑ r ∈ K, F r
    calc
      _ = ∑ r ∈ J ∩ K, F r := by
        symm
        apply Finset.sum_subset (Finset.inter_subset_left)
        intro r hr ha
        exact lowCrossingResponse_zero_of_outside p _ r
          (fun hh => ha (Finset.mem_inter.mpr ⟨hr,hKey r hh.2⟩))
      _ = _ := by
        apply Finset.sum_subset (Finset.inter_subset_right)
        intro r hr ha
        have hJ : r ∉ J := fun hJ => ha (Finset.mem_inter.mpr ⟨hJ,hr⟩)
        have hL : ¬ (r.natAbs ≤ sharpenedGrid.strip ∧ (r-1).natAbs ≤ sharpenedGrid.strip) :=
          fun hh => hJ ((mem_insideVerticalLayers _ _).mpr hh)
        simp [F,localLowCrossingResponse,hL]
  · rw [roundedLowEntry_row_zero_of_outside p (by omega)]
    unfold localLowRowResponse
    rw [sharpenedGrid.row_index _ hp,ite_eq_right h,Nat.cast_zero,zero_div]

end PeriodicAcoustic.Class62

