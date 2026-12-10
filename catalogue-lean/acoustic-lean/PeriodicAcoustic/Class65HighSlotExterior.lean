import PeriodicAcoustic.Class65HighSlotRowBound
import PeriodicAcoustic.Class65DetuningRounding

/-! Reduction of the unrounded high commutator tails to a finite exact
rounded comparison at the two boundary layers. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 Class62

private theorem slotOutputOffset_bound (s : HighLaurentSlot) :
    -2 ≤ (highLaurentSlotKey s 0).1.2 ∧ (highLaurentSlotKey s 0).1.2 ≤ 2 := by
  obtain ⟨n,d,b,a⟩ := s
  have ha := axialHopLabel_vertical_le a
  cases d <;> cases b <;>
    simp only [highLaurentSlotKey, slotEndpoints, hopInputRow, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem slotKeyAt_axial_translate (n r b : ℤ) (s : HighLaurentSlot) :
    (slotKeyAt (n,r) s).1.1 = (slotKeyAt (n,b) s).1.1 ∧
      (slotKeyAt (n,r) s).2.1.1 = (slotKeyAt (n,b) s).2.1.1 := by
  simp only [slotKeyAt, highLaurentSlotKey_translate s (slotLayerAt (n,r) s),
    highLaurentSlotKey_translate s (slotLayerAt (n,b) s)]
  exact ⟨trivial,trivial⟩

private theorem norm_highLaurentSlotCoefficient_eq (p : DetuningRegime) (s : HighLaurentSlot) (r : ℤ)
    (hr : ¬ (r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip)) :
    ‖GaussianRat.toComplex (p.highLaurentSlotCoefficient s r)‖ =
      ‖GaussianRat.toComplex (p.axialHopGaussian
        (if s.2.2.1 then (slotEndpoints s 0).2.1 else (slotEndpoints s 0).1.1) s.2.2.2)‖ *
        ((p.removedCrossing : ℝ)/|2*(r : ℝ)-1|) := by
  obtain ⟨n,d,b,a⟩ := s
  cases d <;> cases b <;>
    simp only [highLaurentSlotCoefficient, detunedCrossingGaussian, hr, ite_false,
      Bool.false_eq_true, ite_true, map_mul, map_neg, norm_neg, norm_mul, GaussianRat.toComplex_star,
      Complex.norm_conj, p.norm_crossingEntry] <;> ring

def boundarySlotRowResponse (p : DetuningRegime) (i : DetuningRow) : ℕ :=
  ∑ s : HighLaurentSlot,
    if (slotKeyAt i s).1 = i then
      sharpenedRoundedModulus (p.highLaurentSlotCoefficient s (slotLayerAt i s)) *
        (100000*iterationSeedMilli (slotKeyAt i s).2.1.1)
    else 0

theorem highSlotRowContribution_le_boundary (p : DetuningRegime)
    (x : DetuningRow → ℝ)
    (hx : ∀ j, p.updatedLayers < j.2.natAbs → x j = (100000*iterationSeedMilli j.1 : ℕ))
    (n r : ℤ) (hr : p.checkedLayers ≤ r.natAbs) :
    let b : ℤ := if 0 ≤ r then p.checkedLayers else -(p.checkedLayers : ℤ)
    (∑ s, p.highSlotRowContribution x (n,r) s) ≤
      (p.boundarySlotRowResponse (n,b) : ℝ)/100000000 := by
  dsimp only
  let b : ℤ := if 0 ≤ r then p.checkedLayers else -(p.checkedLayers : ℤ)
  have hSep1 : p.strip + 4 < p.checkedLayers := by cases p <;> decide +kernel
  have hSep2 : p.updatedLayers + 2 < p.checkedLayers := by cases p <;> decide +kernel
  have hb : b.natAbs = p.checkedLayers := by
    dsimp [b]
    split <;> simp
  unfold boundarySlotRowResponse
  simp only [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro s _
  let v := slotLayerAt (n,r) s
  let w := slotLayerAt (n,b) s
  let j := (slotKeyAt (n,r) s).2.1
  let k := (slotKeyAt (n,b) s).2.1
  have hOffset := slotOutputOffset_bound s
  have hInput : (r-j.2).natAbs ≤ 2 := by
    have h := (highLaurentSlotKey_support s v).2.2.1
    change ((slotKeyAt (n,r) s).1.2-j.2).natAbs ≤ 2 at h
    rwa [slotKeyAt_outputVert] at h
  have hj : p.updatedLayers < j.2.natAbs := by omega
  have hv : ¬ (v.natAbs ≤ p.strip ∧ (v-1).natAbs ≤ p.strip) := by
    dsimp [v, slotLayerAt]
    omega
  have hw : ¬ (w.natAbs ≤ p.strip ∧ (w-1).natAbs ≤ p.strip) := by
    dsimp [w, slotLayerAt]
    omega
  have hDen : |2*(w : ℝ)-1| ≤ |2*(v : ℝ)-1| := by
    have hI : |2*w-1| ≤ |2*v-1| := by
      have hvEq : v = r-(highLaurentSlotKey s 0).1.2 := rfl
      have hwEq : w = b-(highLaurentSlotKey s 0).1.2 := rfl
      by_cases h : 0 ≤ r
      · have hB : b = p.checkedLayers := by simp [b,h]
        have hwPos : 0 ≤ 2*w-1 := by omega
        have hvPos : 0 ≤ 2*v-1 := by omega
        rw [abs_of_nonneg hwPos,abs_of_nonneg hvPos]
        omega
      · have hB : b = -(p.checkedLayers : ℤ) := by simp [b,h]
        have hwNeg : 2*w-1 ≤ 0 := by omega
        have hvNeg : 2*v-1 ≤ 0 := by omega
        rw [abs_of_nonpos hwNeg,abs_of_nonpos hvNeg]
        omega
    exact_mod_cast hI
  have hwPos : 0 < |2*(w : ℝ)-1| := by
    have hI : (0 : ℤ) < |2*w-1| := abs_pos.mpr (by omega)
    exact_mod_cast hI
  have hAx := slotKeyAt_axial_translate n r b s
  have he : (slotKeyAt (n,r) s).1 = (n,r) ↔ (slotKeyAt (n,b) s).1 = (n,b) := by
    rw [Prod.ext_iff,Prod.ext_iff,slotKeyAt_outputVert,slotKeyAt_outputVert,hAx.1]
    constructor <;> intro h <;> exact ⟨h.1,rfl⟩
  unfold highSlotRowContribution
  by_cases hs : (slotKeyAt (n,r) s).1 = (n,r)
  · rw [ite_eq_left hs, ite_eq_left (he.mp hs), Nat.cast_mul]
    change ‖GaussianRat.toComplex (p.highLaurentSlotCoefficient s v)‖ * x j ≤
      (sharpenedRoundedModulus (p.highLaurentSlotCoefficient s w) : ℝ) *
        ((100000*iterationSeedMilli k.1 : ℕ) : ℝ)/100000000
    rw [hx j hj, show j.1 = k.1 from hAx.2, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right (?_ : _ ≤ _) (Nat.cast_nonneg _)
    refine (?_ : _ ≤ ‖GaussianRat.toComplex (p.highLaurentSlotCoefficient s w)‖).trans
      (sharpenedRoundedModulus_dominates _)
    rw [p.norm_highLaurentSlotCoefficient_eq s v hv, p.norm_highLaurentSlotCoefficient_eq s w hw]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left p.removedCrossing_pos.le hwPos hDen) (norm_nonneg _)
  · rw [ite_eq_right hs,ite_eq_right (fun hh => hs (he.mpr hh))]
    simp

end PeriodicAcoustic.Class65.DetuningRegime
