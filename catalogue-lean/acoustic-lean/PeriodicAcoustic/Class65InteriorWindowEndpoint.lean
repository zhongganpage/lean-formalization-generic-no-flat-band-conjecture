import PeriodicAcoustic.Class65ExteriorRowCertificate
import PeriodicAcoustic.Class65InteriorWitness
import PeriodicAcoustic.Class65InteriorLowRows
import PeriodicAcoustic.Class65InteriorHighRows
import PeriodicAcoustic.Class62DetuningGridIndex
import PeriodicAcoustic.Class59HighEndpoint

/-! The finite literal interior arithmetic is the remaining condition for
an exact Class 65 high-energy exclusion. The physical estimates and the
full infinite exterior are built into this endpoint. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 (TransversePhase)
open Class62

def interiorRowCheck (p : DetuningRegime) (i : DetuningRow) : Prop :=
    10*(p.lowRowResponseNat p.witnessWeight i + p.highRowResponseNat p.witnessWeight i) ≤
      p.ratioPPM*p.diagonalWeightMilli i.1*p.witnessWeight i

private theorem globalErrorWeight_eq_zero_off_axial (p : DetuningRegime) (i j : DetuningRow)
    (hi : ¬ (-5 ≤ i.1 ∧ i.1 ≤ 4)) : p.globalErrorWeight i j = 0 := by
  have hHigh : p.highWeight i j = 0 := by
    unfold highWeight
    apply Finset.sum_eq_zero
    intro k _
    rw [p.fullHighLaurentCoefficient_eq_zero_outside (i,j,(k.val : ℤ)-2) (fun h => hi h.1),map_zero,norm_zero]
  have hLow : p.roundedLowWeight i j = 0 := by
    have hBase {t : LowPlacement} (ht : t ∈ p.baseLowPlacements) :
        (-5 ≤ t.1.1.1 ∧ t.1.1.1 ≤ 4) ∧ (-5 ≤ t.1.2.1 ∧ t.1.2.1 ≤ 4) := by
      obtain ⟨e,he,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨a,_,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
      have hn : e.1 = 0 ∨ e.1 = 1 := by simpa using (Finset.mem_product.mp (Finset.mem_toList.mp he)).1
      exact ⟨forceInput_axial_mem_core (e.1-2,e.2-1) b (by dsimp; omega),
        forceInput_axial_mem_core e a (by omega)⟩
    have hAll (t : LowPlacement) (ht : t ∈ p.roundedLowPlacements) : -5 ≤ t.1.1.1 ∧ t.1.1.1 ≤ 4 := by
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
    have hAx := hAll t ht
    rw [h] at hAx
    exact hi hAx
  simp [globalErrorWeight,hHigh,hLow]

set_option maxHeartbeats 800000 in
theorem globalErrorWeight_rows_of_interior (p : DetuningRegime)
    (hCheck : ∀ i : Fin p.grid.size, (p.grid.row i).2.natAbs ≤ p.checkedLayers →
      p.interiorRowCheck (p.grid.row i)) (i : DetuningRow) :
    (∑' j, p.globalErrorWeight i j*(p.witnessWeight j : ℝ)) ≤
      ((p.ratioPPM : ℝ)/1000000)*p.physicalRowWeight i*p.witnessWeight i := by
  by_cases hi : -5 ≤ i.1 ∧ i.1 ≤ 4
  · by_cases hr : i.2.natAbs ≤ p.checkedLayers
    · have hIn : p.grid.contains i = true :=
        (p.grid.contains_eq_true_iff i).mpr ⟨hi.1,hi.2,hr.trans (Nat.sub_le _ _)⟩
      let k : Fin p.grid.size := ⟨p.grid.index i,p.grid.index_lt_size i hIn⟩
      have hk : p.grid.row k = i := p.grid.row_index i hIn
      have h := hCheck k (by simpa only [hk] using hr)
      rw [hk] at h
      have hH : Summable (fun j => p.roundedHighWeight i j * (p.witnessWeight j : ℝ)) :=
        summable_of_hasFiniteSupport ((p.roundedHighWeight_finite_row i).subset
          (fun j h => fun hz => h (by simp [hz])))
      have hLfin : Function.HasFiniteSupport (p.roundedLowWeight i) := by
        apply (p.roundedLowWeight_finite_pairs.image Prod.snd).subset
        intro j hj
        exact ⟨(i,j),hj,rfl⟩
      have hL : Summable (fun j => p.roundedLowWeight i j * (p.witnessWeight j : ℝ)) :=
        summable_of_hasFiniteSupport (hLfin.subset (fun j h => fun hz => h (by simp [hz])))
      have hSum : Summable (fun j => (p.roundedLowWeight i j+p.roundedHighWeight i j)*(p.witnessWeight j : ℝ)) := by
        simpa only [add_mul] using hL.add hH
      have hLe (j : DetuningRow) : p.globalErrorWeight i j*(p.witnessWeight j : ℝ) ≤
          (p.roundedLowWeight i j+p.roundedHighWeight i j)*(p.witnessWeight j : ℝ) := by
        unfold globalErrorWeight
        exact mul_le_mul_of_nonneg_right (add_le_add (le_refl _) (p.highWeight_le_rounded i j)) (Nat.cast_nonneg _)
      have hLeSum := (p.globalErrorWeight_summable_row (fun j => (p.witnessWeight j : ℝ)) i).tsum_le_tsum hLe hSum
      refine hLeSum.trans ?_
      simp_rw [add_mul]
      rw [hL.tsum_add hH,p.roundedLowWeight_row_eq_response,p.roundedHighWeight_row_eq_response,physicalRowWeight]
      unfold interiorRowCheck at h
      have h' : 10*((p.lowRowResponseNat p.witnessWeight i : ℝ) + (p.highRowResponseNat p.witnessWeight i : ℝ)) ≤
          (p.ratioPPM : ℝ)*(p.diagonalWeightMilli i.1 : ℝ)*(p.witnessWeight i : ℝ) := by
        exact_mod_cast h
      linarith only [h']
    · have hExt := p.globalErrorWeight_row_le_exterior (fun j => (p.witnessWeight j : ℝ))
        (fun _ => Nat.cast_nonneg _) (fun j hj => by rw [p.witnessWeight_frozen j hj])
        i.1 i.2 hi.1 hi.2 (le_of_lt (lt_of_not_ge hr))
      refine hExt.trans ?_
      have hRatio : p.outsideRatioPPM ≤ p.ratioPPM := by cases p <;> decide +kernel
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (by unfold physicalRowWeight; positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hRatio) (by norm_num)
  · simp_rw [p.globalErrorWeight_eq_zero_off_axial i _ hi,zero_mul,tsum_zero]
    unfold physicalRowWeight
    positivity

theorem normalizedPencil_injective_of_interior_check (p : DetuningRegime)
    (hCheck : ∀ i : Fin p.grid.size, (p.grid.row i).2.natAbs ≤ p.checkedLayers →
      p.interiorRowCheck (p.grid.row i))
    {e β : ℝ} (hβ : HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β) :
    Function.Injective (p.normalizedPencil e (zeroVerticalPhase β)) := by
  have hRatio : p.ratioPPM < 1000000 := by cases p <;> decide +kernel
  have hRatio' : (p.ratioPPM : ℝ) < 1000000 := by exact_mod_cast hRatio
  exact p.normalizedPencil_injective_of_globalError_rows hβ (by linarith only [hRatio'])
    (fun j => p.witnessWeight j) (fun j => by exact_mod_cast p.witnessWeight_pos j)
    (p.globalErrorWeight_rows_of_interior hCheck)

theorem not_flat_of_normalizedPencil_injective (p : DetuningRegime) (e : ℝ) (β : TransversePhase)
    (h : Function.Injective (p.normalizedPencil e β)) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  apply not_flat_of_complex_injective _ Class49.tensor.boundedField (1/50) (by norm_num)
    Class49.elliptic _ (p.normalizedPhase β)
  intro u v huv
  apply h
  simp only [normalizedPencil, smul_apply, huv]

theorem noFlatOn_highEnergy_of_interior_check (p : DetuningRegime)
    (hCheck : ∀ i : Fin p.grid.size, (p.grid.row i).2.natAbs ≤ p.checkedLayers →
      p.interiorRowCheck (p.grid.row i)) :
    NoFlatOn Class49.tensor.field (Ici (Class56.physicalScale*(p.uniformCutoff : ℝ))) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E/Class56.physicalScale
  have he : (p.uniformCutoff : ℝ) ≤ e := by
    have hE' : Class56.physicalScale*(p.uniformCutoff : ℝ) ≤ E := hE
    exact (le_div_iff₀ Class56.physicalScale_pos).mpr (by simpa only [mul_comm] using hE')
  obtain ⟨β,_,hβ⟩ := p.exists_horizontalPhase he
  have hScale : Class56.physicalScale*e = E := by
    dsimp [e]
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hScale]
  exact p.not_flat_of_normalizedPencil_injective e (zeroVerticalPhase β)
    (p.normalizedPencil_injective_of_interior_check hCheck hβ)

end PeriodicAcoustic.Class65.DetuningRegime
