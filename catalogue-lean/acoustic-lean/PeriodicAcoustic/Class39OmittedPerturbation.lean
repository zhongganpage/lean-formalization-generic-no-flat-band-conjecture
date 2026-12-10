import PeriodicAcoustic.Class39PotentialLagEnvelope
import PeriodicAcoustic.Class39UniformTruncation

/-! Perturbations are added only to the bounded omitted crossings. The
same-sign elliptic parts may use the actual perturbed coefficient. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

theorem summable_omittedAxialLag_of_majorant (N : ℕ) (W : AxialBlockFamily) (e : ℤ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hW : ∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j) :
    Summable (omittedAxialLag N W) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => omittedAxialLag_opNorm_le N W j (he j) (hW j)) hs).of_norm

private theorem omittedAxialLag_physical_add (N : ℕ) (s : ℂ)
    (A B U V : CellL2 →L[ℂ] CellL2) (j : ℤ) :
    omittedAxialLag N (class39OmittedBlocks s (A+B) (U+V)) j =
      omittedAxialLag N (class39OmittedBlocks s A U) j +
      omittedAxialLag N (class39OmittedBlocks s B V) j := by
  unfold omittedAxialLag
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ext1 f
  simp only [projectedAxialBlock,class39OmittedBlocks,ContinuousLinearMap.comp_apply,
    add_apply,smul_apply,smul_add,map_add]
  abel

/-- The exact omitted operator is additive in the principal difference
and its bounded scalar correction, with absolute summability supplied by
the axial envelopes. -/
theorem omittedAxialOperator_physical_add (N : ℕ) (s : ℂ)
    (A B U V : CellL2 →L[ℂ] CellL2)
    (hA : Summable (omittedAxialLag N (class39OmittedBlocks s A U)))
    (hB : Summable (omittedAxialLag N (class39OmittedBlocks s B V))) :
    omittedAxialOperator N (class39OmittedBlocks s (A+B) (U+V)) =
      omittedAxialOperator N (class39OmittedBlocks s A U) +
      omittedAxialOperator N (class39OmittedBlocks s B V) := by
  simp only [omittedAxialOperator,omittedAxialLag_physical_add]
  exact hA.tsum_add hB

theorem summable_omittedAxialLag_physical_add (N : ℕ) (s : ℂ)
    (A B U V : CellL2 →L[ℂ] CellL2)
    (hA : Summable (omittedAxialLag N (class39OmittedBlocks s A U)))
    (hB : Summable (omittedAxialLag N (class39OmittedBlocks s B V))) :
    Summable (omittedAxialLag N (class39OmittedBlocks s (A+B) (U+V))) := by
  exact (hA.add hB).congr (fun j => (omittedAxialLag_physical_add N s A B U V j).symm)

private theorem class39OmittedLagBudget_scale (N : ℕ) (s : ℂ) (ε : ℝ) (j : ℤ) :
    class39OmittedLagBudget N s (axialDerivativeEnvelope ε ε) (axialPotentialLagEnvelope ε ε) j =
      ε * class39OmittedLagBudget N s (axialDerivativeEnvelope 1 1) (axialPotentialLagEnvelope 1 1) j := by
  by_cases h : j = 0
  · simp only [class39OmittedLagBudget,axialDerivativeEnvelope,axialPotentialLagEnvelope,h,ite_true]
    ring
  · simp only [class39OmittedLagBudget,axialDerivativeEnvelope,axialPotentialLagEnvelope,h,ite_false,div_eq_mul_inv]
    ring

/-- For fixed cutoff and complex phase the omitted perturbation has
arbitrarily small physical operator norm under uniformly small axial
derivative bounds. No bounds on transverse derivatives enter. -/
theorem exists_small_omittedAxialOperator_of_derivative_bounds
    (N : ℕ) (s : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (d U : Cell → ℝ)
      (hds : SmoothPeriodicScalar (fun x => (d x : ℂ)))
      (hUs : SmoothPeriodicScalar (fun x => (U x : ℂ))),
      (∀ x, |d x| ≤ ε) → (∀ x, ‖((scalarMomentum 0)^[4] (fun y => (d y : ℂ))) x‖ ≤ ε) →
      (∀ x, |U x| ≤ ε) → (∀ x, ‖((scalarMomentum 0)^[2] (fun y => (U y : ℂ))) x‖ ≤ ε) →
      let Ω := class39OmittedBlocks s
        (axialProfileMultiplier d (Complex.continuous_re.comp hds.continuous))
        (axialProfileMultiplier U (Complex.continuous_re.comp hUs.continuous))
      Summable (omittedAxialLag N Ω) ∧ ‖omittedAxialOperator N Ω‖ ≤ δ := by
  let e := class39OmittedLagBudget N s (axialDerivativeEnvelope 1 1) (axialPotentialLagEnvelope 1 1)
  have he : ∀ j, 0 ≤ e j := class39OmittedLagBudget_nonneg N s _ _
    (axialDerivativeEnvelope_nonneg zero_le_one zero_le_one) (axialPotentialLagEnvelope_nonneg zero_le_one zero_le_one)
  let B := ∑' j, e j
  have hB : 0 ≤ B := tsum_nonneg he
  let ε := δ/(1+B)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨ε,hε,fun d U hds hUs hd hD hU hV => ?_⟩
  let Ω := class39OmittedBlocks s
    (axialProfileMultiplier d (Complex.continuous_re.comp hds.continuous))
    (axialProfileMultiplier U (Complex.continuous_re.comp hUs.continuous))
  let eε := class39OmittedLagBudget N s (axialDerivativeEnvelope ε ε) (axialPotentialLagEnvelope ε ε)
  obtain ⟨hne,hsum,hlag⟩ := class39OmittedBlocks_lag_data N s d U
    (Complex.continuous_re.comp hds.continuous) (Complex.continuous_re.comp hUs.continuous)
    hds hUs hd hD hU hV
  refine ⟨summable_omittedAxialLag_of_majorant N Ω eε hne hsum hlag,?_⟩
  refine (omittedAxialOperator_norm_le N Ω eε hne hsum hlag).trans ?_
  simp_rw [show ∀ j, eε j = ε * e j from class39OmittedLagBudget_scale N s ε]
  rw [tsum_mul_left]
  change ε*B ≤ δ
  calc
    ε*B ≤ ε*(1+B) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ = δ := div_mul_cancel₀ _ (by positivity)

end PeriodicAcoustic.Class39
