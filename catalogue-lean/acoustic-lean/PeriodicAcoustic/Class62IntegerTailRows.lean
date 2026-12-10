import PeriodicAcoustic.Class62IntegerTailPhysical

/-! The exact unrounded whole-lattice high row is bounded by the checked
two boundary rows, including all layers outside the stored box. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class62

private theorem list_sum_cast_div (L : List ℕ) :
    (L.sum : ℝ)/100000000 = (L.map (fun m : ℕ => (m : ℝ)/100000000)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]

theorem fullHighEntry_tail_le_boundary (p : DetuningRow) (hn : -5 ≤ p.1 ∧ p.1 ≤ 4)
    (hr : 29 ≤ p.2.natAbs) :
    (∑' q, fullHighEntry sharpenedGrid.strip p q*(sharpenedGlobalWitness q : ℝ)) ≤
      (754953/1000000 : ℝ)*((signedWeightMilli p.1 : ℝ)/1000)*sharpenedGlobalWitness p := by
  let a : Fin 10 := ⟨(p.1+5).toNat,by omega⟩
  let s : ℤ := if 0 ≤ p.2 then 29 else -29
  let L := localFastHighKeys (p.1,0)
  have hA : (a.val : ℤ)-5 = p.1 := by dsimp [a]; omega
  have hTab := highLocalGroupTable_eq a
  rw [hA] at hTab
  have hN : (localHighKeys p).Nodup := by
    unfold localHighKeys
    exact detuningKey_eraseDups_nodup _
  have hK (k : HorizontalLaurentKey) (hk : k ∈ L) : k.1 = (p.1,0) := by
    change k ∈ localFastHighKeys (p.1,0) at hk
    rw [localFastHighKeys_eq] at hk
    exact ((mem_localHighKeys_iff _ _).mp hk).1
  have hWeight (k : HorizontalLaurentKey) (hk : k ∈ L) :
      sharpenedGlobalWitness (translateHighKey p.2 k).2.1 = 100000*iterationSeedMilli k.2.1.1 := by
    have hTr : translateHighKey p.2 k ∈ localFastHighKeys p := by
      rw [localFastHighKeys_translate]
      exact List.mem_map.mpr ⟨k,hk,rfl⟩
    rw [localFastHighKeys_eq] at hTr
    obtain ⟨hP,t,v,hE⟩ := (mem_localHighKeys_iff _ _).mp hTr
    have hBand := highSlotKey_bounds t v
    dsimp only at hBand
    rw [hE,hP] at hBand
    have hFar : 26 ≤ (translateHighKey p.2 k).2.1.2.natAbs := by omega
    rw [sharpenedGlobalWitness_outer _ hFar]
    rfl
  have hBound :
      (∑' q, fullHighEntry sharpenedGrid.strip p q*(sharpenedGlobalWitness q : ℝ)) ≤
        (sharpenedTailTableRow a s : ℝ)/100000000 := by
    rw [fullHighEntry_row_eq_key_sum]
    unfold localHighKeySet
    rw [List.sum_toFinset _ hN,← localFastHighKeys_eq,localFastHighKeys_translate,List.map_map]
    unfold sharpenedTailTableRow
    rw [hTab,highLocalStaticGroups,List.map_map,list_sum_cast_div,List.map_map]
    apply List.sum_le_sum
    intro k hk
    dsimp only [Function.comp_apply]
    rw [hWeight k hk]
    unfold sharpenedTailGroupNumerator
    push_cast
    rw [mul_div_right_comm]
    have hNorm := fullHighCoefficient_translated_tail_le p k (hK k hk) hr
    dsimp only at hNorm
    push_cast at hNorm
    exact mul_le_mul_of_nonneg_right hNorm
      (by positivity)
  refine hBound.trans ?_
  have hNat : 10*sharpenedTailTableRow a s ≤
      754953*signedWeightMilli p.1*(100000*iterationSeedMilli p.1) := by
    have h := sharpenedTailTable_boundary a
    dsimp only at h
    rw [hA] at h
    unfold s
    split
    · exact h.2
    · exact h.1
  rw [sharpenedGlobalWitness_outer _ (by omega)]
  have hReal : (10 : ℝ)*sharpenedTailTableRow a s ≤
      754953*signedWeightMilli p.1*((100000*iterationSeedMilli p.1 : ℕ) : ℝ) := by exact_mod_cast hNat
  nlinarith only [hReal]

end PeriodicAcoustic.Class62

