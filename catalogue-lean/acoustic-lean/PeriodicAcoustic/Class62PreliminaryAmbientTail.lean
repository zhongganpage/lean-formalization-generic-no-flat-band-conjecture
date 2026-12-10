import PeriodicAcoustic.Class62PreliminaryAmbientInterior

/-! Every exterior weighted row is bounded by its same-side layer-31
row. Both witness weights are the fixed seed and the rounded exterior
coefficient decreases with the appropriate denominator. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class62

private def preliminaryShiftRow (δ : ℤ) (p : DetuningRow) : DetuningRow :=
  (p.1,p.2+δ)

private theorem preliminaryShiftRow_injective (δ : ℤ) :
    Function.Injective (preliminaryShiftRow δ) := by
  intro p q h
  have hA := congrArg Prod.fst h
  have hR := congrArg Prod.snd h
  dsimp [preliminaryShiftRow] at hA hR
  exact Prod.ext hA (by omega)

private theorem preliminaryRead_shift_le (δ : ℤ) (p a b : DetuningRow) (u v : ℕ)
    (hUV : u ≤ v)
    (ha : 28 ≤ a.2.natAbs) (hb : 28 ≤ b.2.natAbs)
    (ha' : 28 ≤ (a.2+δ).natAbs) (hb' : 28 ≤ (b.2+δ).natAbs) :
    preliminaryAmbientRead preliminaryGlobalWitness (preliminaryShiftRow δ p)
        (preliminaryShiftRow δ a,preliminaryShiftRow δ b,u) ≤
      preliminaryAmbientRead preliminaryGlobalWitness p (a,b,v) := by
  have hA : preliminaryGlobalWitness (preliminaryShiftRow δ a) = preliminaryGlobalWitness a := by
    rw [preliminaryGlobalWitness_outer _ ha', preliminaryGlobalWitness_outer _ ha]
    rfl
  have hB : preliminaryGlobalWitness (preliminaryShiftRow δ b) = preliminaryGlobalWitness b := by
    rw [preliminaryGlobalWitness_outer _ hb', preliminaryGlobalWitness_outer _ hb]
    rfl
  unfold preliminaryAmbientRead
  dsimp only
  rw [hA,hB]
  apply add_le_add
  · by_cases h : a = p
    · simp [h,Nat.mul_le_mul_right _ hUV]
    · have h' := (preliminaryShiftRow_injective δ).ne h
      simp [h,h']
  · by_cases h : b = p
    · simp [h,Nat.mul_le_mul_right _ hUV]
    · have h' := (preliminaryShiftRow_injective δ).ne h
      simp [h,h']

private theorem preliminarySum_map_le {A : Type} (L : List A) (f g : A → ℕ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem preliminaryAmbientCrossingResponse_tail_le (a n r s k : ℤ)
    (hn : -1 ≤ n ∧ n ≤ 2)
    (hSide : (s = 31 ∧ 31 ≤ r) ∨ (s = -31 ∧ r ≤ -31))
    (hk : -1 ≤ k ∧ k ≤ 2) :
    preliminaryAmbientCrossingResponse preliminaryGlobalWitness (a,r) n (r+k) ≤
      preliminaryAmbientCrossingResponse preliminaryGlobalWitness (a,s) n (s+k) := by
  let δ := r-s
  have hR : ¬ (r+k).natAbs ≤ 19 := by omega
  have hS : ¬ (s+k).natAbs ≤ 19 := by omega
  have hPos : (a,r) = preliminaryShiftRow δ (a,s) := by
    refine Prod.ext ?_ ?_
    · rfl
    · dsimp [preliminaryShiftRow,δ]
      omega
  have hAtA : (n,r+k) = preliminaryShiftRow δ (n,s+k) := by
    refine Prod.ext ?_ ?_
    · rfl
    · dsimp [preliminaryShiftRow,δ]
      omega
  have hAtB : (n-2,r+k-1) = preliminaryShiftRow δ (n-2,s+k-1) := by
    refine Prod.ext ?_ ?_
    · rfl
    · dsimp [preliminaryShiftRow,δ]
      omega
  have hU : preliminaryRawForceData (n,r+k) =
      (preliminaryRawForceData (n,s+k)).map (shiftLowForceData δ) := by
    rw [show r+k = s+k+δ by dsimp [δ]; omega, preliminaryRawForceData_shift]
  have hV : preliminaryRawForceData (n-2,r+k-1) =
      (preliminaryRawForceData (n-2,s+k-1)).map (shiftLowForceData δ) := by
    rw [show r+k-1 = s+k-1+δ by dsimp [δ]; omega, preliminaryRawForceData_shift]
  have hCoeff (u : ℕ) : exteriorPlacement n (r+k) u ≤ exteriorPlacement n (s+k) u := by
    rcases hSide with ⟨rfl,hr⟩ | ⟨rfl,hr⟩
    · exact preliminaryExteriorPlacement_shift_pos _ _ _ _ hr hk.1
    · exact preliminaryExteriorPlacement_shift_neg _ _ _ _ hr hk.2
  unfold preliminaryAmbientCrossingResponse preliminaryProcedurePairsWith
  dsimp only
  rw [ite_eq_right (fun h => hR h.1), ite_eq_right (fun h => hS h.1)]
  simp only [List.map_append,List.sum_append]
  rw [hU,hV]
  simp only [List.map_map, Function.comp_def]
  apply Nat.add_le_add
  · apply preliminarySum_map_le
    intro u hu
    have huV := (preliminaryRawForceData_bounds (p := (n,s+k)) (a := u)
      (by dsimp only; omega) hu).2.2
    dsimp only at huV
    rw [hPos,hAtB]
    simpa only [shiftLowForceData,preliminaryShiftRow, add_comm δ u.1.2] using
      (preliminaryRead_shift_le δ (a,s) u.1 (n-2,s+k-1) _ _ (hCoeff u.2)
        (by omega) (by omega) (by dsimp [δ]; omega) (by dsimp [δ]; omega))
  · apply preliminarySum_map_le
    intro v hv
    have hvV := (preliminaryRawForceData_bounds (p := (n-2,s+k-1)) (a := v)
      (by dsimp only; omega) hv).2.2
    dsimp only at hvV
    rw [hPos,hAtA]
    simpa only [shiftLowForceData,preliminaryShiftRow, add_comm δ v.1.2] using
      (preliminaryRead_shift_le δ (a,s) v.1 (n,s+k) _ _ (hCoeff v.2)
        (by omega) (by omega) (by dsimp [δ]; omega) (by dsimp [δ]; omega))

theorem preliminaryAmbientEntry_tail_le_boundary (a r s : ℤ)
    (hSide : (s = 31 ∧ 31 ≤ r) ∨ (s = -31 ∧ r ≤ -31)) :
    (∑' q, preliminaryAmbientEntry (a,r) q*(preliminaryGlobalWitness q : ℝ)) ≤
      ∑' q, preliminaryAmbientEntry (a,s) q*(preliminaryGlobalWitness q : ℝ) := by
  rw [preliminaryAmbientEntry_weightedRow, preliminaryAmbientEntry_weightedRow]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  norm_cast
  let δ := r-s
  have hKeys :
      preliminaryLayerKeys (a,r) = (preliminaryLayerKeys (a,s)).image (fun i => i+δ) := by
    ext t
    rw [mem_preliminaryLayerKeys, Finset.mem_image]
    dsimp only
    constructor
    · intro ht
      refine ⟨t-δ,(mem_preliminaryLayerKeys _ _).mpr ?_,by omega⟩
      dsimp [δ]
      omega
    · rintro ⟨u,hu,rfl⟩
      have h := (mem_preliminaryLayerKeys _ _).mp hu
      dsimp [δ] at h ⊢
      omega
  apply Finset.sum_le_sum
  intro n _
  rw [hKeys, Finset.sum_image]
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := (mem_preliminaryLayerKeys _ _).mp hv
    have h := preliminaryAmbientCrossingResponse_tail_le a (highLaurentTop n)
      r s (v-s) (highLaurentTop_mem n) hSide (by dsimp only at hv'; omega)
    rw [show r+(v-s) = v+δ by dsimp [δ]; omega,
      show s+(v-s) = v by omega] at h
    exact h
  · intro v _ w _ he
    dsimp only at he
    omega

#print axioms preliminaryAmbientCrossingResponse_tail_le
#print axioms preliminaryAmbientEntry_tail_le_boundary

end PeriodicAcoustic.Class62
