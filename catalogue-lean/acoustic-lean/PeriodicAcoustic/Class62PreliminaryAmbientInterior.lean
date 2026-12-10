import PeriodicAcoustic.Class62PreliminaryAmbientRows

/-! On the preliminary interior the infinite comparison has exactly the
tested principal weighted row response. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class62

open private preliminarySum_flatMap from PeriodicAcoustic.Class62PreliminaryProgramLocal

private theorem preliminaryRawForceData_in_low_box (n r : ℤ)
    (hn : -3 ≤ n ∧ n ≤ 2) (hr : r.natAbs ≤ 19) :
    preliminaryRawForceData (n,r) = localForceData preliminaryGrid (n,r) := by
  rw [← preliminaryRawForceData_filter]
  symm
  apply List.filter_eq_self.mpr
  intro a ha
  obtain ⟨h1,h2,h3⟩ := preliminaryRawForceData_bounds (p := (n,r)) (a := a) hn ha
  apply (preliminaryGrid.contains_eq_true_iff _).mpr
  refine ⟨h1,h2,?_⟩
  change a.1.2.natAbs ≤ 33
  dsimp only at h3
  omega

private theorem preliminaryAmbientRead_inside (p a b : DetuningRow) (v : ℕ)
    (ha : preliminaryGrid.contains a = true) (hb : preliminaryGrid.contains b = true) :
    preliminaryAmbientRead preliminaryGlobalWitness p (a,b,v) =
      preliminaryReadSymmetric (fun i => preliminaryStoredWitness.getD i 0) p a b v := by
  unfold preliminaryAmbientRead preliminaryReadSymmetric
  simp only [preliminaryGlobalWitness_inside a ha, preliminaryGlobalWitness_inside b hb]

private theorem preliminaryAmbientExterior_read_sum
    (L : List (DetuningRow × ℕ)) (p b : DetuningRow) (value : ℕ → ℕ)
    (hIn : ∀ u ∈ L, u.1 = p ∨ b = p →
      preliminaryGrid.contains u.1 = true ∧ preliminaryGrid.contains b = true) :
    ((L.map fun u => preliminaryAmbientRead preliminaryGlobalWitness p (u.1,b,value u.2))).sum =
      if preliminaryGrid.contains b then
        (((L.filter fun u => preliminaryGrid.contains u.1).map fun u =>
          preliminaryReadSymmetric (fun j => preliminaryStoredWitness.getD j 0)
            p u.1 b (value u.2))).sum
      else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hA := hIn a (List.mem_cons_self)
    have hTail := ih (fun u hu => hIn u (List.mem_cons_of_mem a hu))
    simp only [List.map_cons, List.sum_cons]
    rw [hTail]
    by_cases hb : preliminaryGrid.contains b = true
    · by_cases ha : preliminaryGrid.contains a.1 = true
      · simp [hb,ha,preliminaryAmbientRead_inside p a.1 b (value a.2) ha hb]
      · have hAP : a.1 ≠ p := fun h => ha (hA (Or.inl h)).1
        have hBP : b ≠ p := fun h => ha (hA (Or.inr h)).1
        simp [hb,ha,preliminaryAmbientRead,hAP,hBP]
    · have hAP : a.1 ≠ p := fun h => hb (hA (Or.inl h)).2
      have hBP : b ≠ p := fun h => hb (hA (Or.inr h)).2
      simp [hb,preliminaryAmbientRead,hAP,hBP]

theorem preliminaryAmbientCrossingResponse_interior (p : DetuningRow) (n r : ℤ)
    (hn : -1 ≤ n ∧ n ≤ 2) (hp : p.2.natAbs ≤ 31) :
    preliminaryAmbientCrossingResponse preliminaryGlobalWitness p n r =
      preliminaryCrossingRead (localForceData preliminaryGrid)
        (fun j => preliminaryStoredWitness.getD j 0) p n r := by
  by_cases hLow : r.natAbs ≤ preliminaryGrid.strip ∧ (r-1).natAbs ≤ preliminaryGrid.strip
  · have hU := preliminaryRawForceData_in_low_box n r (by omega) hLow.1
    have hV := preliminaryRawForceData_in_low_box (n-2) (r-1) (by omega) hLow.2
    unfold preliminaryAmbientCrossingResponse preliminaryProcedurePairsWith preliminaryCrossingRead
    dsimp only
    rw [ite_eq_left hLow,ite_eq_left hLow,hU,hV,List.map_flatMap]
    apply congrArg List.sum
    apply congrArg List.flatten
    apply List.map_congr_left
    intro u hu
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact preliminaryAmbientRead_inside p u.1 v.1 _
      (preliminaryLocalForce_bounds hu).1 (preliminaryLocalForce_bounds hv).1
  · have hLeft (u : DetuningRow × ℕ) (hu : u ∈ preliminaryRawForceData (n,r))
        (hEq : u.1 = p ∨ (n-2,r-1) = p) :
        preliminaryGrid.contains u.1 = true ∧ preliminaryGrid.contains (n-2,r-1) = true := by
      have hMem : (u.1,(n-2,r-1),exteriorPlacement n r u.2) ∈
          preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r := by
        unfold preliminaryProcedurePairsWith
        rw [ite_eq_right hLow]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
      apply preliminaryRawPair_inside_of_either_interior hn hMem
      rcases hEq with h | h
      · exact Or.inl (h.symm ▸ hp)
      · exact Or.inr (h.symm ▸ hp)
    have hRight (v : DetuningRow × ℕ) (hv : v ∈ preliminaryRawForceData (n-2,r-1))
        (hEq : v.1 = p ∨ (n,r) = p) :
        preliminaryGrid.contains v.1 = true ∧ preliminaryGrid.contains (n,r) = true := by
      have hMem : (v.1,(n,r),exteriorPlacement n r v.2) ∈
          preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r := by
        unfold preliminaryProcedurePairsWith
        rw [ite_eq_right hLow]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
      apply preliminaryRawPair_inside_of_either_interior hn hMem
      rcases hEq with h | h
      · exact Or.inl (h.symm ▸ hp)
      · exact Or.inr (h.symm ▸ hp)
    unfold preliminaryAmbientCrossingResponse preliminaryProcedurePairsWith preliminaryCrossingRead
    dsimp only
    rw [ite_eq_right hLow,ite_eq_right hLow,List.map_append,List.sum_append]
    simp only [List.map_map,Function.comp_def]
    rw [preliminaryAmbientExterior_read_sum _ _ _ _ hLeft,
      preliminaryAmbientExterior_read_sum _ _ _ _ hRight,
      preliminaryRawForceData_filter,preliminaryRawForceData_filter]

private theorem preliminaryLayerKeys_list_nodup (p : DetuningRow) :
    ([p.2-1,p.2,p.2+1,p.2+2] : List ℤ).Nodup := by
  have h1 : p.2-1 ≠ p.2 := by omega
  have h2 : p.2-1 ≠ p.2+1 := by omega
  have h3 : p.2-1 ≠ p.2+2 := by omega
  have h4 : p.2 ≠ p.2+1 := by omega
  have h5 : p.2 ≠ p.2+2 := by omega
  have h6 : p.2+1 ≠ p.2+2 := by omega
  simp [h1,h2,h3,h4,h5,h6]

theorem preliminaryAmbientEntry_interior_row (p : DetuningRow)
    (hp : preliminaryGrid.contains p = true) (hr : p.2.natAbs ≤ 31) :
    (∑' q, preliminaryAmbientEntry p q*(preliminaryGlobalWitness q : ℝ)) =
      (preliminaryLocalRowResponse preliminaryStoredWitness (preliminaryGrid.index p) : ℝ)/100000000 := by
  rw [preliminaryAmbientEntry_weightedRow]
  apply congrArg (fun k : ℕ => (k : ℝ)/100000000)
  unfold preliminaryLocalRowResponse preliminaryLocalRowResponseWith
  rw [preliminaryGrid.row_index p hp, preliminarySum_flatMap, listSum_finRange_low]
  apply Finset.sum_congr rfl
  intro a _
  rw [← List.sum_toFinset _ (preliminaryLayerKeys_list_nodup p)]
  apply Finset.sum_congr rfl
  intro r _
  exact preliminaryAmbientCrossingResponse_interior p _ r (highLaurentTop_mem a) hr

#print axioms preliminaryAmbientCrossingResponse_interior
#print axioms preliminaryAmbientEntry_interior_row

end PeriodicAcoustic.Class62
