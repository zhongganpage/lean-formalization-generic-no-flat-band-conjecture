import PeriodicAcoustic.Class40IrrationalBridgeTruncation

/-! The bounded omission is linear under summable axial lags, and its
norm is small under small axial derivative budgets. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class40

open Class37 Class39

attribute [local instance] circleHaarMeasureSpace

private theorem omittedDistinctAxialLag_add (N : ℕ) (z : ℂ)
    (A B : CellL2 →L[ℂ] CellL2) (j : ℤ) :
    omittedAxialLag N (distinctAxialHopBlocks z (A+B)) j =
      omittedAxialLag N (distinctAxialHopBlocks z A) j +
      omittedAxialLag N (distinctAxialHopBlocks z B) j := by
  unfold omittedAxialLag
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ext1 f
  by_cases h : r = r-j
  · simp only [distinctAxialHopBlocks,ite_eq_left h,projectedAxialBlock,ContinuousLinearMap.comp_apply,
      zero_apply,map_zero,add_apply,add_zero]
  · simp only [distinctAxialHopBlocks,ite_eq_right h,projectedAxialBlock,ContinuousLinearMap.comp_apply,
      smul_apply,add_apply,map_smul,map_add,smul_add]

theorem omittedDistinctAxialOperator_add (N : ℕ) (z : ℂ) (A B : CellL2 →L[ℂ] CellL2)
    (hA : Summable (omittedAxialLag N (distinctAxialHopBlocks z A)))
    (hB : Summable (omittedAxialLag N (distinctAxialHopBlocks z B))) :
    omittedAxialOperator N (distinctAxialHopBlocks z (A+B)) =
      omittedAxialOperator N (distinctAxialHopBlocks z A) +
      omittedAxialOperator N (distinctAxialHopBlocks z B) := by
  simp only [omittedAxialOperator,omittedDistinctAxialLag_add]
  exact hA.tsum_add hB

theorem summable_omittedDistinctAxialLag_add (N : ℕ) (z : ℂ) (A B : CellL2 →L[ℂ] CellL2)
    (hA : Summable (omittedAxialLag N (distinctAxialHopBlocks z A)))
    (hB : Summable (omittedAxialLag N (distinctAxialHopBlocks z B))) :
    Summable (omittedAxialLag N (distinctAxialHopBlocks z (A+B))) :=
  (hA.add hB).congr (fun j => (omittedDistinctAxialLag_add N z A B j).symm)

private theorem distinctAxialLagBudget_scale (N : ℕ) (z : ℂ) (ε : ℝ) (j : ℤ) :
    class39OmittedLagBudget N z (axialDerivativeEnvelope ε ε) (fun _ => 0) j =
      ε * class39OmittedLagBudget N z (axialDerivativeEnvelope 1 1) (fun _ => 0) j := by
  by_cases h : j = 0
  · simp only [class39OmittedLagBudget,axialDerivativeEnvelope,h,ite_true]
    ring
  · simp only [class39OmittedLagBudget,axialDerivativeEnvelope,h,ite_false,div_eq_mul_inv]
    ring

/-- The physical omitted part of a sufficiently small smooth axial
perturbation has arbitrarily small norm. The derivative budget contains
only the zeroth and fourth axial derivatives. -/
theorem exists_small_distinct_omittedAxialOperator_of_derivative_bounds
    (N : ℕ) (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (d : Cell → ℝ) (hds : SmoothPeriodicScalar (fun x => (d x : ℂ))),
      (∀ x, |d x| ≤ ε) →
      (∀ x, ‖((scalarMomentum 0)^[4] (fun y => (d y : ℂ))) x‖ ≤ ε) →
      let W := distinctAxialHopBlocks z (Class43.axialProfileMultiplier d
        (Complex.continuous_re.comp hds.continuous))
      Summable (omittedAxialLag N W) ∧ ‖omittedAxialOperator N W‖ ≤ δ := by
  let e := class39OmittedLagBudget N z (axialDerivativeEnvelope 1 1) (fun _ => 0)
  have he : ∀ j, 0 ≤ e j := class39OmittedLagBudget_nonneg N z _ _
    (axialDerivativeEnvelope_nonneg zero_le_one zero_le_one) (fun _ => le_rfl)
  let B := ∑' j, e j
  have hB : 0 ≤ B := tsum_nonneg he
  let ε := δ/(1+B)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨ε,hε,fun d hds h0 h4 => ?_⟩
  let hd : Continuous d := Complex.continuous_re.comp hds.continuous
  let W := distinctAxialHopBlocks z (Class43.axialProfileMultiplier d hd)
  let eε := class39OmittedLagBudget N z (axialDerivativeEnvelope ε ε) (fun _ => 0)
  obtain ⟨hε₀,hεS,hW,hSum⟩ := distinctAxialHopBlocks_lag_data N z d hd hds hε.le hε.le h0 h4
  refine ⟨hSum,(omittedAxialOperator_norm_le N W eε hε₀ hεS hW).trans ?_⟩
  simp_rw [show ∀ j, eε j = ε*e j from distinctAxialLagBudget_scale N z ε]
  rw [tsum_mul_left]
  change ε*B ≤ δ
  calc
    _ ≤ ε*(1+B) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ = δ := div_mul_cancel₀ _ (by positivity)

end PeriodicAcoustic.Class40
