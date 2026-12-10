import PeriodicAcoustic.Class38DegreeTwoBridge

/-! The two physical bridge entries are exactly multiplication by the
second axial Fourier coefficient and its conjugate. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem axialSliceFourierCoeff_neg (α : Cell → ℝ) (y : TransverseCell) (j : ℤ) :
    axialSliceFourierCoeff α y (-j) = conj (axialSliceFourierCoeff α y j) := by
  unfold axialSliceFourierCoeff fourierCoeff
  simp only [smul_eq_mul, neg_neg]
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [map_mul, Complex.conj_ofReal, ← fourier_neg, neg_neg]

private theorem axialL2Projection_supported (r : ℤ) (f : CellL2) :
    AxialL2SupportedOn ({r} : Set ℤ) (axialL2Projection r f) := by
  intro n hn
  have hn' : n 0 ≠ r := hn
  rw [axialL2Projection_coeff, ite_eq_right hn']

private theorem axialL2Projection_orthogonal (r m : ℤ) (hrm : r ≠ m) (u : CellL2) :
    axialL2Projection r (axialL2Projection m u) = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,axialL2Projection_coeff,axialL2Projection_coeff,
    ← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases hn : n 0 = r
  · rw [ite_eq_left hn,ite_eq_right (hn ▸ hrm)]
  · rw [ite_eq_right hn]

private theorem bridge_pair_of_labels {r m : ℤ} (hrm : r ≠ m)
    (α : Cell → ℝ) (hα : Continuous α) (c : ℂ) (f g : CellL2) :
    inner ℂ (axialL2Projection r f)
      ((c • ((axialL2Projection r).comp ((axialProfileMultiplier α hα).comp (axialL2Projection m)) +
        (axialL2Projection m).comp ((axialProfileMultiplier α hα).comp (axialL2Projection r))))
        (axialL2Projection m g)) =
      c * ∫ y : TransverseCell, axialSliceFourierCoeff α y (r-m)*
        (conj (transverseSectorForcing r f y)*transverseSectorForcing m g y) := by
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, axialL2Projection_idempotent,
    axialL2Projection_orthogonal r m hrm g, map_zero, add_zero, inner_smul_right, ← axialL2Projection_inner]
  rw [axialProfileMultiplier_pair_eq_slice α hα (axialL2Projection_supported r f)
    (axialL2Projection_supported m g)]
  simp only [transverseSectorForcing,axialL2Projection_idempotent]

/-- From axial label `-1` to `1`, only the second slice coefficient occurs. -/
theorem degreeTwoAxialBridge_plus_minus_entry (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (f g : CellL2) :
    inner ℂ (axialL2Projection 1 f) (degreeTwoAxialBridge α hα τ (axialL2Projection (-1) g)) =
      -(((2*Real.pi)^2+τ^2 : ℝ) : ℂ) * ∫ y : TransverseCell, axialSliceFourierCoeff α y 2 *
        (conj (transverseSectorForcing 1 f y)*transverseSectorForcing (-1) g y) := by
  unfold degreeTwoAxialBridge
  simpa only [show (1 : ℤ)-(-1) = 2 by decide] using
    bridge_pair_of_labels (r := 1) (m := -1) (by decide) α hα _ f g

/-- The reverse entry uses the conjugate of the same slice coefficient. -/
theorem degreeTwoAxialBridge_minus_plus_entry (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (f g : CellL2) :
    inner ℂ (axialL2Projection (-1) f) (degreeTwoAxialBridge α hα τ (axialL2Projection 1 g)) =
      -(((2*Real.pi)^2+τ^2 : ℝ) : ℂ) * ∫ y : TransverseCell, conj (axialSliceFourierCoeff α y 2) *
        (conj (transverseSectorForcing (-1) f y)*transverseSectorForcing 1 g y) := by
  unfold degreeTwoAxialBridge
  rw [add_comm ((axialL2Projection 1).comp ((axialProfileMultiplier α hα).comp (axialL2Projection (-1))))
    ((axialL2Projection (-1)).comp ((axialProfileMultiplier α hα).comp (axialL2Projection 1)))]
  simpa only [show (-1 : ℤ)-1 = -2 by decide,axialSliceFourierCoeff_neg] using
    bridge_pair_of_labels (r := -1) (m := 1) (by decide) α hα _ f g

end PeriodicAcoustic.Class38
