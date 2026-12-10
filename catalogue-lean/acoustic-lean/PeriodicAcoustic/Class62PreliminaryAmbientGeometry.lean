import PeriodicAcoustic.Class62PreliminaryProgramLocal

/-! The extended preliminary witness and the geometry of its
unclipped force stencils. -/

namespace PeriodicAcoustic.Class62

def preliminaryGlobalWitness (p : DetuningRow) : ℕ :=
  if preliminaryGrid.contains p then preliminaryStoredWitness.getD (preliminaryGrid.index p) 0
  else 100000 * iterationSeedMilli p.1

theorem preliminaryGlobalWitness_inside (p : DetuningRow) (hp : preliminaryGrid.contains p = true) :
    preliminaryGlobalWitness p = preliminaryStoredWitness.getD (preliminaryGrid.index p) 0 := by
  simp [preliminaryGlobalWitness,hp]

theorem preliminaryGlobalWitness_outer (p : DetuningRow) (hr : 28 ≤ p.2.natAbs) :
    preliminaryGlobalWitness p = 100000 * iterationSeedMilli p.1 := by
  unfold preliminaryGlobalWitness
  split
  · rename_i hp
    have h := preliminaryStoredWitness_outer (preliminaryGrid.index_lt_size p hp)
      (by rwa [preliminaryGrid.row_index p hp])
    rwa [preliminaryGrid.row_index p hp] at h
  · rfl

theorem preliminaryGlobalWitness_pos (p : DetuningRow) : 0 < preliminaryGlobalWitness p := by
  unfold preliminaryGlobalWitness
  split
  · rename_i hp
    exact Nat.lt_of_lt_of_le (by decide : 0 < 1680514)
      (preliminaryStoredWitness_entry_lower _ (preliminaryGrid.index_lt_size _ hp))
  · have h : 0 < iterationSeedMilli p.1 := by unfold iterationSeedMilli; split <;> decide
    exact Nat.mul_pos (by decide) h

def preliminaryRawForceData (p : DetuningRow) : List (DetuningRow × ℕ) :=
  (List.finRange 5).flatMap fun a =>
    (List.finRange 3).filterMap fun b =>
      let k := (a,b)
      let v := forceInputGrid p k
      if v = 0 then none else some (forceInput p k,v)

theorem preliminaryRawForceData_filter (p : DetuningRow) :
    (preliminaryRawForceData p).filter (fun a => preliminaryGrid.contains a.1) =
      localForceData preliminaryGrid p := by
  unfold preliminaryRawForceData localForceData
  rw [List.filter_flatMap]
  apply congrArg (List.flatMap · (List.finRange 5))
  funext a
  rw [List.filter_filterMap]
  apply congrArg (List.filterMap · (List.finRange 3))
  funext b
  by_cases hv : forceInputGrid p (a,b) = 0
  · simp [hv,Option.filter]
  · cases h : preliminaryGrid.contains (forceInput p (a,b)) <;> simp [hv,h,Option.filter]

theorem preliminaryRawForceData_bounds {p : DetuningRow} {a : DetuningRow × ℕ}
    (hp : -3 ≤ p.1 ∧ p.1 ≤ 2) (ha : a ∈ preliminaryRawForceData p) :
    -5 ≤ a.1.1 ∧ a.1.1 ≤ 4 ∧ (a.1.2-p.2).natAbs ≤ 1 := by
  unfold preliminaryRawForceData at ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hi
  dsimp only at hj
  split at hj
  · contradiction
  · cases hj
    have hA := forceInput_axial_mem_core p (i,j) hp
    exact ⟨hA.1,hA.2,forceInput_vertical_le_one p (i,j)⟩

theorem preliminaryRawForceData_shift (n r t : ℤ) :
    preliminaryRawForceData (n,r+t) =
      (preliminaryRawForceData (n,r)).map (shiftLowForceData t) := by
  unfold preliminaryRawForceData
  rw [List.map_flatMap]
  apply congrArg (List.flatMap · (List.finRange 5))
  funext a
  rw [List.map_filterMap]
  apply congrArg (List.filterMap · (List.finRange 3))
  funext b
  have hGrid : forceInputGrid (n,r+t) (a,b) = forceInputGrid (n,r) (a,b) := rfl
  have hPos : forceInput (n,r+t) (a,b) =
      (shiftLowForceData t (forceInput (n,r) (a,b),forceInputGrid (n,r) (a,b))).1 := by
    apply Prod.ext
    · rfl
    · simp only [forceInput,shiftLowForceData]
      omega
  simp only [hGrid,hPos]
  by_cases hv : forceInputGrid (n,r) (a,b) = 0
  · simp [hv]
  · simp [hv,shiftLowForceData]

private theorem preliminaryExterior_denominator_pos (r : ℤ) :
    0 < 10*(2*r-1).natAbs := by
  have h : (2*r-1 : ℤ) ≠ 0 := by omega
  exact Nat.mul_pos (by decide) (Int.natAbs_pos.mpr h)

theorem preliminaryExteriorPlacement_le_of_abs_le (n r s : ℤ) (u : ℕ)
    (h : (2*s-1).natAbs ≤ (2*r-1).natAbs) :
    exteriorPlacement n r u ≤ exteriorPlacement n s u := by
  unfold exteriorPlacement
  have hInt : (roundUpQuotient (centerCrossingMilli n*u) (10*(2*r-1).natAbs) : ℤ) ≤
      (roundUpQuotient (centerCrossingMilli n*u) (10*(2*s-1).natAbs) : ℤ) := by
    rw [roundUpQuotient_eq_intCeil _ _ (preliminaryExterior_denominator_pos r),
      roundUpQuotient_eq_intCeil _ _ (preliminaryExterior_denominator_pos s)]
    apply Int.ceil_mono
    apply div_le_div_of_nonneg_left (by positivity)
    · exact_mod_cast preliminaryExterior_denominator_pos s
    · exact_mod_cast Nat.mul_le_mul_left 10 h
  exact_mod_cast hInt

theorem preliminaryExteriorPlacement_shift_pos (n r k : ℤ) (u : ℕ)
    (hr : 31 ≤ r) (hk : -1 ≤ k) :
    exteriorPlacement n (r+k) u ≤ exteriorPlacement n (31+k) u := by
  apply preliminaryExteriorPlacement_le_of_abs_le
  omega

theorem preliminaryExteriorPlacement_shift_neg (n r k : ℤ) (u : ℕ)
    (hr : r ≤ -31) (hk : k ≤ 2) :
    exteriorPlacement n (r+k) u ≤ exteriorPlacement n (-31+k) u := by
  apply preliminaryExteriorPlacement_le_of_abs_le
  omega

#print axioms preliminaryGlobalWitness_outer
#print axioms preliminaryGlobalWitness_pos
#print axioms preliminaryRawForceData_filter
#print axioms preliminaryRawForceData_bounds
#print axioms preliminaryRawForceData_shift
#print axioms preliminaryExteriorPlacement_shift_pos
#print axioms preliminaryExteriorPlacement_shift_neg

end PeriodicAcoustic.Class62
