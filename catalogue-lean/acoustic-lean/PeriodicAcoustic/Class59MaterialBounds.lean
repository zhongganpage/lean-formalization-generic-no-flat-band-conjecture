import PeriodicAcoustic.Class59MaterialPhysicalPair
import PeriodicAcoustic.Class59LowSignedMatrix
import PeriodicAcoustic.Class59PhysicalRowErrors

/-! Integrate physical block comparisons in the exact Fourier Hilbert
norms used by the high and low transverse estimates. -/

noncomputable section

open Filter Matrix MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class59

attribute [local instance] circleHaarMeasureSpace

private theorem physicalRow_sq_integrable (u : RetainedBlocks) (i : RetainedRow) :
    Integrable (fun y : Class43.TransverseCell => ‖transversePhysicalRow i u y‖^2) volume := by
  simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using
    (L2.integrable_inner (𝕜 := ℂ) (transversePhysicalRow i u) (transversePhysicalRow i u)).re

private theorem integral_physicalRow_sq (u : RetainedBlocks) (i : RetainedRow) :
    (∫ y : Class43.TransverseCell, ‖transversePhysicalRow i u y‖^2) =
      ‖transverseCoordinate i u‖^2 := by
  rw [← transversePhysicalRow_norm]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem physicalWeightedRows_integrable (u : RetainedBlocks) (c : Fin 4 → ℝ) :
    Integrable (fun y : Class43.TransverseCell =>
      ∑ i : RetainedRow, c i.1*‖transversePhysicalRow i u y‖^2) volume :=
  integrable_finsetSum _ (fun i _ => (physicalRow_sq_integrable u i).const_mul (c i.1))

theorem physicalWeightedRows_integral (u : RetainedBlocks) (c : Fin 4 → ℝ) :
    (∫ y : Class43.TransverseCell, ∑ i : RetainedRow, c i.1*‖transversePhysicalRow i u y‖^2) =
      ∑ i : Fin 4, c i*‖transversePair i u‖^2 := by
  rw [integral_finsetSum _ (fun i _ => (physicalRow_sq_integrable u i).const_mul (c i.1))]
  simp only [integral_const_mul,integral_physicalRow_sq,Fintype.sum_prod_type,transversePair_norm_sq,Finset.mul_sum]

/-- A pointwise diagonal bound on the physical matrix symbol passes to
the exact transverse Fourier quadratic form. -/
theorem transverseMaterialOperator_ge_of_pointwise (D : RetainedMatrix) (A : Fin 5 → RetainedMatrix)
    (c : Fin 4 → ℝ)
    (h : ∀ (y : Class43.TransverseCell) (v : RetainedRow → ℂ),
      (∑ i, c i.1*‖v i‖^2) ≤ (star v ⬝ᵥ (transverseMaterialSymbol D A y *ᵥ v)).re)
    (u : RetainedBlocks) :
    (∑ i : Fin 4, c i*‖transversePair i u‖^2) ≤
      (inner ℂ (transverseMaterialOperator (blockCLM D) (fun k => blockCLM (A k)) u) u).re := by
  rw [← inner_conj_symm (𝕜 := ℂ),Complex.conj_re,
    transverseMaterialOperator_pairing_eq_integral,← RCLike.re_eq_complex_re,
    ← integral_re (transverseMaterialSymbol_pairing_integrable D A u u),← physicalWeightedRows_integral]
  exact integral_mono_ae (physicalWeightedRows_integrable u c)
    (transverseMaterialSymbol_pairing_integrable D A u u).re
    (Eventually.of_forall fun y => by
      simpa only [RCLike.re_eq_complex_re] using h y (fun i => transversePhysicalRow i u y))

/-- The literal low-negative allowance bounds the retained operator on all
transverse Fourier blocks, hence also on the low disk. -/
theorem retainedFourierOperator_ge_neg_lowNegativeAllowance (u : RetainedBlocks) :
    -lowNegativeAllowance u ≤ (inner ℂ (retainedFourierOperator u) u).re := by
  have h : ∀ (y : Class43.TransverseCell) (v : RetainedRow → ℂ),
      (∑ i, -(nu i.1 : ℝ)*‖v i‖^2) ≤
        (star v ⬝ᵥ (transverseMaterialSymbol (retainedComplexCoefficient 0)
          (fun k => retainedComplexCoefficient (resonantShift k)) y *ᵥ v)).re := by
    intro y v
    simp only [retainedMaterialSymbol_eq,neg_mul,Finset.sum_neg_distrib]
    exact retainedSignedMatrix_quadratic_ge_neg y v
  change -lowNegativeAllowance u ≤ (inner ℂ (transverseMaterialOperator
    (blockCLM (retainedComplexCoefficient 0))
    (fun k => blockCLM (retainedComplexCoefficient (resonantShift k))) u) u).re
  simpa only [lowNegativeAllowance,neg_mul,Finset.sum_neg_distrib] using
    transverseMaterialOperator_ge_of_pointwise _ _ (fun i => -(nu i : ℝ)) h u

end PeriodicAcoustic.Class59
