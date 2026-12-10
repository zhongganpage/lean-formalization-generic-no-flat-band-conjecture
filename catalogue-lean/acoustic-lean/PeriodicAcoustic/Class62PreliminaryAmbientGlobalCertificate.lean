import PeriodicAcoustic.Class62PreliminaryAmbientTail
import PeriodicAcoustic.Class62FullPhysicalRows

/-! The exact finite preliminary checker implies the weighted row
bound for the entire infinite preliminary comparison. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class62

private theorem preliminaryAmbientEntry_interior_bound
    (hc : checkPreliminaryWitness preliminaryRows preliminaryStoredWitness = true)
    (p : DetuningRow) (hn : -5 ≤ p.1 ∧ p.1 ≤ 4) (hr : p.2.natAbs ≤ 31) :
    (∑' q, preliminaryAmbientEntry p q*(preliminaryGlobalWitness q : ℝ)) ≤
      (997555/1000000 : ℝ)*fullSignedRowWeight p*preliminaryGlobalWitness p := by
  have hp : preliminaryGrid.contains p = true :=
    (preliminaryGrid.contains_eq_true_iff p).mpr ⟨hn.1,hn.2,by change _ ≤ 33; omega⟩
  let i := preliminaryGrid.index p
  have hi : i < preliminaryGrid.size := preliminaryGrid.index_lt_size p hp
  have hCoord : preliminaryGrid.row i = p := preliminaryGrid.row_index p hp
  have hNat := preliminaryWitness_row_check hc hi (by rwa [hCoord])
  rw [preliminaryRows_response_eq_local _ i hi (by rwa [hCoord]), hCoord,
    ← preliminaryGlobalWitness_inside p hp] at hNat
  have hReal : (10 : ℝ)*preliminaryLocalRowResponse preliminaryStoredWitness i ≤
      997555*(signedWeightMilli p.1 : ℝ)*preliminaryGlobalWitness p := by exact_mod_cast hNat
  have hWeight : fullSignedRowWeight p = (signedWeightMilli p.1 : ℝ)/1000 := by
    unfold fullSignedRowWeight signedCoreLabels
    rw [ite_eq_left (Finset.mem_Icc.mpr hn)]
  rw [preliminaryAmbientEntry_interior_row p hp hr, hWeight]
  nlinarith only [hReal]

theorem preliminaryAmbientEntry_global_bound
    (hc : checkPreliminaryWitness preliminaryRows preliminaryStoredWitness = true)
    (p : DetuningRow) :
    (∑' q, preliminaryAmbientEntry p q*(preliminaryGlobalWitness q : ℝ)) ≤
      (997555/1000000 : ℝ)*fullSignedRowWeight p*preliminaryGlobalWitness p := by
  by_cases hn : -5 ≤ p.1 ∧ p.1 ≤ 4
  · by_cases hr : p.2.natAbs ≤ 31
    · exact preliminaryAmbientEntry_interior_bound hc p hn hr
    · obtain ⟨n,r⟩ := p
      let s : ℤ := if 0 ≤ r then 31 else -31
      have hSide : (s = 31 ∧ 31 ≤ r) ∨ (s = -31 ∧ r ≤ -31) := by
        dsimp [s]
        split <;> dsimp only at hr <;> omega
      have hS : s.natAbs = 31 := by
        rcases hSide with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
      have hSeed : preliminaryGlobalWitness (n,s) = preliminaryGlobalWitness (n,r) := by
        rw [preliminaryGlobalWitness_outer _ (by dsimp only; omega),
          preliminaryGlobalWitness_outer _ (by dsimp only at hr; dsimp only; omega)]
      have hWeight : fullSignedRowWeight (n,s) = fullSignedRowWeight (n,r) := rfl
      refine (preliminaryAmbientEntry_tail_le_boundary n r s hSide).trans ?_
      rw [← hSeed, ← hWeight]
      exact preliminaryAmbientEntry_interior_bound hc (n,s) hn (by dsimp only; omega)
  · have hWeight : fullSignedRowWeight p = 0 := by
      unfold fullSignedRowWeight signedCoreLabels
      rw [ite_eq_right (fun h => hn (Finset.mem_Icc.mp h))]
    rw [preliminaryAmbientEntry_weightedRow,hWeight]
    have hZero :
        (∑ a : Fin 4, ∑ r ∈ preliminaryLayerKeys p,
          preliminaryAmbientCrossingResponse preliminaryGlobalWitness p (highLaurentTop a) r) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro r _
      exact preliminaryAmbientCrossingResponse_zero_of_off_axial _ _ _ _ (highLaurentTop_mem a) hn
    rw [hZero]
    norm_num

#print axioms preliminaryAmbientEntry_global_bound

end PeriodicAcoustic.Class62
