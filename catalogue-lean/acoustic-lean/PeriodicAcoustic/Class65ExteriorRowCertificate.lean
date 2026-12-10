import PeriodicAcoustic.Class65HighSlotExterior
import PeriodicAcoustic.Class65SemanticGlobalComparison
import PeriodicAcoustic.Class62SharpenedSupport

/-! Both constant tails satisfy the source exterior ratios. The check
rounds each direct slot, so only forty finite row comparisons are needed. -/

noncomputable section

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

theorem roundedLowWeight_eq_zero_of_exterior (p : DetuningRegime) (i j : DetuningRow)
    (hi : p.checkedLayers ≤ i.2.natAbs) : p.roundedLowWeight i j = 0 := by
  have hSep : p.strip + 1 < p.checkedLayers := by cases p <;> decide +kernel
  have hBase {t : LowPlacement} (ht : t ∈ p.baseLowPlacements) :
      t.1.1.2.natAbs ≤ p.strip+1 ∧ t.1.2.2.natAbs ≤ p.strip+1 := by
    obtain ⟨e,he,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨a,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    have hr := (p.mem_lowVerticalLayers e.2).mp ((Finset.mem_product.mp (Finset.mem_toList.mp he)).2)
    exact ⟨forceInput_inside_widened_strip (e.1-2,e.2-1) b p.strip hr.2,
      forceInput_inside_widened_strip e a p.strip hr.1⟩
  have hAll (t : LowPlacement) (ht : t ∈ p.roundedLowPlacements) :
      t.1.1.2.natAbs ≤ p.strip+1 := by
    rcases List.mem_append.mp ht with ht | ht
    · exact (hBase ht).1
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact (hBase hv).2
  unfold roundedLowWeight
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  apply ite_eq_right
  intro h
  have hb := hAll t ht
  rw [h] at hb
  change i.2.natAbs ≤ p.strip+1 at hb
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem boundarySlotRowResponse_literal (p : DetuningRegime) (i : Fin 10) :
    let n : ℤ := (i.val : ℤ)-5
    let C := p.outsideRatioPPM*p.diagonalWeightMilli n*(100000*iterationSeedMilli n)
    10*p.boundarySlotRowResponse (n,p.checkedLayers) ≤ C ∧
      10*p.boundarySlotRowResponse (n,-(p.checkedLayers : ℤ)) ≤ C := by
  cases p <;> fin_cases i <;> decide +kernel

/-- The checked tail response bounds the physical comparison for every
exterior row whenever the weights are the prescribed constant seeds there. -/
theorem globalErrorWeight_row_le_exterior (p : DetuningRegime)
    (x : DetuningRow → ℝ) (hxNonneg : ∀ i, 0 ≤ x i)
    (hx : ∀ j, p.updatedLayers < j.2.natAbs → x j = (100000*iterationSeedMilli j.1 : ℕ))
    (n r : ℤ) (hnLower : -5 ≤ n) (hnUpper : n ≤ 4) (hr : p.checkedLayers ≤ r.natAbs) :
    (∑' j, p.globalErrorWeight (n,r) j*x j) ≤
      ((p.outsideRatioPPM : ℝ)/1000000)*p.physicalRowWeight (n,r)*x (n,r) := by
  let i : Fin 10 := ⟨(n+5).toNat, by omega⟩
  have hi : (i.val : ℤ)-5 = n := by dsimp [i]; omega
  have h := p.boundarySlotRowResponse_literal i
  dsimp only at h
  rw [hi] at h
  let b : ℤ := if 0 ≤ r then p.checkedLayers else -(p.checkedLayers : ℤ)
  have hB : 10*p.boundarySlotRowResponse (n,b) ≤
      p.outsideRatioPPM*p.diagonalWeightMilli n*(100000*iterationSeedMilli n) := by
    unfold b
    split
    · exact h.1
    · exact h.2
  have hB' : 10*(p.boundarySlotRowResponse (n,b) : ℝ) ≤
      (p.outsideRatioPPM : ℝ)*(p.diagonalWeightMilli n : ℝ)*(100000*iterationSeedMilli n : ℕ) := by
    exact_mod_cast hB
  have hr0 : p.updatedLayers < r.natAbs := by
    have hL : p.updatedLayers < p.checkedLayers := by cases p <;> decide +kernel
    omega
  have hWeight (j : DetuningRow) : p.globalErrorWeight (n,r) j = p.highWeight (n,r) j := by
    unfold globalErrorWeight
    rw [p.roundedLowWeight_eq_zero_of_exterior _ _ hr,zero_add]
  simp_rw [hWeight]
  apply (p.highWeight_row_le_slotNorm x hxNonneg (n,r)).trans
  apply (p.highSlotRowContribution_le_boundary x hx n r hr).trans
  rw [physicalRowWeight, hx (n,r) hr0]
  change (p.boundarySlotRowResponse (n,b) : ℝ)/100000000 ≤ _
  linarith only [hB']

end PeriodicAcoustic.Class65.DetuningRegime
