import PeriodicAcoustic.Class62GlobalComparison
import PeriodicAcoustic.Class62FullLowRows
import PeriodicAcoustic.Class62IntegerTailRows

/-! The physical all-energy cutoff reduces to the finite collection of
interior row tests for the stored positive vector. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class62

def sharpenedInteriorRowsChecked : Prop :=
  ∀ i : ℕ, i < sharpenedGrid.size → (sharpenedGrid.row i).2.natAbs ≤ 29 →
    checkLocalSharpenedRow sharpenedStoredWitness i = true

private theorem roundedLowEntry_eq_zero_of_off_axial (p q : DetuningRow)
    (h : ¬ (-5 ≤ p.1 ∧ p.1 ≤ 4)) : roundedLowEntry sharpenedGrid p q = 0 := by
  unfold roundedLowEntry lowPlacementEntry
  have hZ : ((allLowPlacements sharpenedGrid).map fun t =>
      if t.1 = p ∧ t.2.1 = q then t.2.2 else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    apply ite_eq_right
    intro he
    unfold allLowPlacements at ht
    obtain ⟨n,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨r,_,ht⟩ := List.mem_flatMap.mp ht
    have hInside := (sharpenedLowPlacement_bounds ht).1
    rw [he.1] at hInside
    exact h ⟨((sharpenedGrid.contains_eq_true_iff p).mp hInside).1,
      ((sharpenedGrid.contains_eq_true_iff p).mp hInside).2.1⟩
  simp [hZ]

theorem sharpenedGlobalWitness_row_certificate (hChecked : sharpenedInteriorRowsChecked)
    (p : DetuningRow) :
    (∑' q, sharpenedComparisonEntry p q*(sharpenedGlobalWitness q : ℝ)) ≤
      (989344/1000000 : ℝ)*fullSignedRowWeight p*sharpenedGlobalWitness p := by
  have hL : Function.HasFiniteSupport (fun q =>
      roundedLowEntry sharpenedGrid p q*(sharpenedGlobalWitness q : ℝ)) :=
    (roundedLowEntry_row_finite sharpenedGrid p).subset (fun q h hz => h (by simp [hz]))
  have hH : Function.HasFiniteSupport (fun q =>
      fullHighEntry sharpenedGrid.strip p q*(sharpenedGlobalWitness q : ℝ)) :=
    (fullHighEntry_row_finite sharpenedGrid.strip p).subset (fun q h hz => h (by simp [hz]))
  simp only [sharpenedComparisonEntry,add_mul]
  rw [(summable_of_hasFiniteSupport hL).tsum_add (summable_of_hasFiniteSupport hH)]
  by_cases hn : -5 ≤ p.1 ∧ p.1 ≤ 4
  · have hW : fullSignedRowWeight p = (signedWeightMilli p.1 : ℝ)/1000 := by
      unfold fullSignedRowWeight signedCoreLabels
      rw [ite_eq_left (Finset.mem_Icc.mpr hn)]
    rw [hW]
    by_cases hr : p.2.natAbs ≤ 29
    · have hp : sharpenedGrid.contains p = true :=
        (sharpenedGrid.contains_eq_true_iff p).mpr ⟨hn.1,hn.2,by change _ ≤ 31; omega⟩
      let i := sharpenedGrid.index p
      have hNat := of_decide_eq_true (hChecked i (sharpenedGrid.index_lt_size _ hp)
        (by rw [sharpenedGrid.row_index p hp]; exact hr))
      change 10*localSharpenedRowResponse sharpenedGrid sharpenedStoredWitness i ≤
        989344*signedWeightMilli (sharpenedGrid.row i).1 * sharpenedStoredWitness.getD i 0 at hNat
      rw [sharpenedGrid.row_index p hp,← sharpenedGlobalWitness_inside _ hp] at hNat
      have hReal : (10 : ℝ)*localSharpenedRowResponse sharpenedGrid sharpenedStoredWitness i ≤
          989344*signedWeightMilli p.1*sharpenedGlobalWitness p := by exact_mod_cast hNat
      rw [roundedLowEntry_interior_row_eq_local p hp]
      refine (add_le_add (le_refl _) (fullHighEntry_interior_row_le_local p hp hr)).trans ?_
      simp only [localSharpenedRowResponse,Nat.cast_add] at hReal
      nlinarith only [hReal]
    · rw [roundedLowEntry_row_zero_of_outside p (by change 18 < p.2.natAbs; omega),zero_add]
      exact (fullHighEntry_tail_le_boundary p hn (by omega)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
  · have hLow (q : DetuningRow) : roundedLowEntry sharpenedGrid p q = 0 :=
      roundedLowEntry_eq_zero_of_off_axial p q hn
    have hHigh (q : DetuningRow) : fullHighEntry sharpenedGrid.strip p q = 0 := by
      unfold fullHighEntry
      have hZ (h : ℤ) : fullHighCoefficient sharpenedGrid.strip (p,q,h) = 0 :=
        fullHighCoefficient_zero_of_off_band _ _ (fun h => hn h.1)
      simp [hZ]
    have hW : fullSignedRowWeight p = 0 := by
      unfold fullSignedRowWeight signedCoreLabels
      rw [ite_eq_right (fun h => hn (Finset.mem_Icc.mp h))]
    simp [hLow,hHigh,hW]

theorem noFlatOn_sharpenedCutoff_of_interior_certificate (hChecked : sharpenedInteriorRowsChecked) :
    NoFlatOn Class49.tensor.field (Set.Ici (372664*Real.pi^2)) := by
  apply noFlatOn_sharpenedCutoff_of_global_row_certificate (fun p => (sharpenedGlobalWitness p : ℝ))
    (fun p => by exact_mod_cast sharpenedGlobalWitness_pos p)
  exact sharpenedGlobalWitness_row_certificate hChecked

end PeriodicAcoustic.Class62

