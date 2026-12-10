import PeriodicAcoustic.Class62FullHighRows
import PeriodicAcoustic.Class62SharpenedStoredWitness

/-! The checked principal positive vector is extended by the fixed
axial seeds, preserving the stored values on the outer layers. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class62

def sharpenedGlobalWitness (p : DetuningRow) : ℕ :=
  if sharpenedGrid.contains p then sharpenedStoredWitness.getD (sharpenedGrid.index p) 0
  else 100000*iterationSeedMilli p.1

theorem sharpenedGlobalWitness_inside (p : DetuningRow) (hp : sharpenedGrid.contains p = true) :
    sharpenedGlobalWitness p = sharpenedStoredWitness.getD (sharpenedGrid.index p) 0 := by
  simp [sharpenedGlobalWitness,hp]

theorem sharpenedGlobalWitness_outer (p : DetuningRow) (hr : 26 ≤ p.2.natAbs) :
    sharpenedGlobalWitness p = 100000*iterationSeedMilli p.1 := by
  unfold sharpenedGlobalWitness
  split
  · rename_i hp
    have h := sharpenedStoredWitness_outer (sharpenedGrid.index_lt_size p hp)
      (by rwa [sharpenedGrid.row_index p hp])
    rwa [sharpenedGrid.row_index p hp] at h
  · rfl

set_option maxRecDepth 12000 in
theorem sharpenedGlobalWitness_pos (p : DetuningRow) : 0 < sharpenedGlobalWitness p := by
  unfold sharpenedGlobalWitness
  split
  · rename_i hp
    have hi := sharpenedGrid.index_lt_size p hp
    have hWeights := sharpenedStoredWitness_weights_valid
    have hSize : sharpenedStoredWitness.size = sharpenedGrid.size := by decide +kernel
    rw [← hSize] at hi
    simp only [checkSharpenedWeights,Bool.and_eq_true] at hWeights
    have h := of_decide_eq_true ((Array.all_eq_true.mp hWeights.2) _ hi)
    rw [Array.getD_eq_getD_getElem?,
      getElem?_pos sharpenedStoredWitness (sharpenedGrid.index p) hi,Option.getD_some]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 1685957) h
  · have h : 0 < iterationSeedMilli p.1 := by unfold iterationSeedMilli; split <;> decide
    exact Nat.mul_pos (by decide) h

theorem detuningKey_eraseDups_nodup (L : List HorizontalLaurentKey) : L.eraseDups.Nodup := by
  cases L with
  | nil => simp
  | cons a L =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨?_,detuningKey_eraseDups_nodup _⟩
      intro h
      have hh := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
      simp at hh
termination_by L.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem fullHighEntry_interior_row_le_local (p : DetuningRow)
    (hp : sharpenedGrid.contains p = true) (hr : p.2.natAbs ≤ 29) :
    (∑' q, fullHighEntry sharpenedGrid.strip p q*(sharpenedGlobalWitness q : ℝ)) ≤
      (localHighRowResponse sharpenedGrid sharpenedStoredWitness (sharpenedGrid.index p) : ℝ)/100000000 := by
  apply (fullHighEntry_row_le_roundedKeys _ sharpenedGlobalWitness p).trans_eq
  apply congrArg (fun m : ℕ => (m : ℝ)/100000000)
  unfold localHighRowResponse
  rw [sharpenedGrid.row_index _ hp]
  have hNodup : (localHighKeys p).Nodup := by
    unfold localHighKeys
    exact detuningKey_eraseDups_nodup _
  rw [← List.sum_toFinset _ hNodup]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hK,s,r,he⟩ := (mem_localHighKeySet_iff p k).mp hk
  have hBand := highSlotKey_bounds s r
  dsimp only at hBand
  rw [he] at hBand
  rw [hK] at hBand
  have hq : sharpenedGrid.contains k.2.1 = true :=
    (sharpenedGrid.contains_eq_true_iff _).mpr ⟨hBand.2.1.1,hBand.2.1.2,by
      change _ ≤ 31
      omega⟩
  rw [sharpenedGlobalWitness_inside _ hq]

end PeriodicAcoustic.Class62

