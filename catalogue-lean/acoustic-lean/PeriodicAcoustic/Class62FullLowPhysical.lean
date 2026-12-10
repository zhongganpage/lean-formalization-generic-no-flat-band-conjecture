import PeriodicAcoustic.Class62LowOffsetRows

/-! The finite symmetric low matrix dominates the actual low-strip
part of the removed second-harmonic pairing. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class59 Class65

theorem sharpenedLowCrossingPair_eq_full (z : DetuningRow → ℝ) (n r : ℤ)
    (hn : -1 ≤ n ∧ n ≤ 2) (hr : r.natAbs ≤ sharpenedGrid.strip)
    (hj : (r-1).natAbs ≤ sharpenedGrid.strip) :
    ((lowCrossingPlacements sharpenedGrid n r).map
      (fun t => ((t.2.2 : ℝ)/100000000)*z t.1*z t.2.1)).sum =
      2 * ∑ a : ForceOffset, ∑ b : ForceOffset,
        ((lowStripPlacement sharpenedGrid n r
          (forceInputGrid (n-2,r-1) b) (forceInputGrid (n,r) a) : ℝ)/100000000) *
        z (forceInput (n-2,r-1) b) * z (forceInput (n,r) a) := by
  let g := sharpenedGrid
  let f (a b : DetuningRow × ℕ) := ((lowStripPlacement g n r b.2 a.2 : ℝ)/100000000)*z b.1*z a.1
  have hZeroA (q : DetuningRow) (b : DetuningRow × ℕ) : f (q,0) b = 0 := by
    simp [f,lowStripPlacement_right_zero]
  have hZeroB (a : DetuningRow × ℕ) (q : DetuningRow) : f a (q,0) = 0 := by
    simp [f,lowStripPlacement_left_zero]
  unfold lowCrossingPlacements
  rw [ite_eq_left ⟨hr,hj⟩]
  simp only [listSum_flatMap_low]
  have hParts (a : DetuningRow × ℕ) (b : DetuningRow × ℕ) :
      ([(a.1,b.1,lowStripPlacement g n r a.2 b.2),(b.1,a.1,lowStripPlacement g n r a.2 b.2)].map
        (fun t : LowDirectedPlacement => ((t.2.2 : ℝ)/100000000)*z t.1*z t.2.1)).sum =
        2*f a b := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,f]
    rw [lowStripPlacement_swap g n r a.2 b.2]
    ring
  calc
    _ = ((localForceData g (n,r)).map fun a =>
        ((localForceData g (n-2,r-1)).map fun b => 2*f a b).sum).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      exact hParts a b
    _ = _ := by
      have hInner (a : DetuningRow × ℕ) :
          ((localForceData g (n-2,r-1)).map fun b => 2*f a b).sum =
            ∑ b : ForceOffset, 2*f a (forceInput (n-2,r-1) b,forceInputGrid (n-2,r-1) b) :=
        localForceData_sum_eq g (n-2,r-1) (fun b => 2*f a b)
          (sharpened_low_forceInput_contains (n-2) (r-1) (by omega) hj) (fun q => by simp [hZeroB])
      simp_rw [hInner]
      rw [localForceData_sum_eq g (n,r) _
        (sharpened_low_forceInput_contains n r (by omega) hr) (fun q => by simp [hZeroA])]
      simp only [Finset.mul_sum]
      rfl

private theorem listSum_toList_low {ι M : Type*} [AddCommMonoid M] (S : Finset ι) (f : ι → M) :
    (S.toList.map f).sum = ∑ i ∈ S, f i := by
  classical
  rw [← List.sum_toFinset _ S.nodup_toList,Finset.toList_toFinset]

theorem neg_lowCrossingSum_le_roundedLowEntry {β e : ℝ}
    (hβ : HorizontalSquaresAvoid e 293 12 β)
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) :
    let f := formGraphValue 0 u;
    -2*(∑ r ∈ insideVerticalLayers sharpenedGrid.strip, ∑ n : Fin 4,
      (horizontalSecondCenterPairing f (highLaurentTop n) r).re) ≤
      ∑' pq : DetuningRow × DetuningRow, roundedLowEntry sharpenedGrid pq.1 pq.2*
        horizontalRowNorm f pq.1*horizontalRowNorm f pq.2 := by
  dsimp only
  let f := formGraphValue 0 u
  rw [roundedLowEntry_pair_eq_placements]
  unfold allLowPlacements
  simp only [listSum_flatMap_low,listSum_finRange_low,listSum_toList_low]
  rw [← Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨ht,hb⟩ := (mem_insideVerticalLayers sharpenedGrid.strip r).mp hr
  have hn := highLaurentTop_mem n
  rw [sharpenedLowCrossingPair_eq_full _ _ _ hn ht hb]
  rw [show (-2 : ℝ) = 2*(-1) by norm_num,mul_assoc,neg_one_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (neg_le_abs _).trans
    (abs_secondCenterLow_le_rounded_placements sharpenedGrid (by decide) hβ u hu _ _ hn ht hb)

end PeriodicAcoustic.Class62

