import PeriodicAcoustic.Class38FiniteHopOperator
import PeriodicAcoustic.Class38PaddedShellProjection
import PeriodicAcoustic.Class38LayeredPhysicalBridgeSum

/-! The finite-hop layered shell estimates transfer to the actual axial
trace by the same row isometries at every index. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Exact layered envelope formula for two arbitrary physical axial rows. -/
theorem finiteAxialHop_layered_pairing (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (r m : ℤ)
    (A₀ : Field) (hA₀ : BoundedField A₀) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A₀ x 1 1 = B (x 2)) (γ : C(UnitAddCircle, ℂ))
    (henv : ∀ y : TransverseCell, axialSliceFourierCoeff α y (r-m) = (B (y 1) : ℂ)*γ (y 0))
    (f g : CellL2) :
    inner ℂ f (finiteAxialHop α hα s r m g) = axialHopMomentum s r m *
      inner ℂ (axialTraceToZero r f) (fieldEntryCLM A₀ hA₀ 1 1 (firstChannelMultiplier γ (axialTraceToZero m g))) := by
  rw [finiteAxialHop_pair_eq_slice,axialTraceToZero_eq_transverseSectorForcing r,
    axialTraceToZero_eq_transverseSectorForcing m,
    layeredPhysical_lifted_separable_pairing A₀ hA₀ B hB hentry γ γ.continuous
      (firstChannelMultiplier γ) (firstChannelMultiplier_ae γ)]
  simp only [henv]

/-- The operator norm of a compressed actual hop is bounded by its
complex momentum factor times the compressed padded shell norm. -/
theorem finiteAxialHop_compression_opNorm_le_of_layered_model
    (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (r m : ℤ)
    (A₀ : Field) (hA₀ : BoundedField A₀) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A₀ x 1 1 = B (x 2)) (γ : C(UnitAddCircle, ℂ))
    (henv : ∀ y : TransverseCell, axialSliceFourierCoeff α y (r-m) = (B (y 1) : ℂ)*γ (y 0))
    (χ Qr Qm : CellL2 →L[ℂ] CellL2) (hχ : χ.adjoint = χ) (hQr : Qr.adjoint = Qr)
    (hr : ∀ f, axialTraceToZero r (χ f) = Qr (axialTraceToZero r f))
    (hm : ∀ f, axialTraceToZero m (χ f) = Qm (axialTraceToZero m f)) {D : ℝ}
    (hmodel : ‖layeredShellBridge Qr Qm (fieldEntryCLM A₀ hA₀ 1 1) γ‖ ≤ D) :
    ‖χ.comp ((finiteAxialHop α hα s r m).comp χ)‖ ≤ ‖axialHopMomentum s r m‖*D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hmodel
  let W := layeredShellBridge Qr Qm (fieldEntryCLM A₀ hA₀ 1 1) γ
  let K := finiteAxialHop α hα s r m
  let Z := axialHopMomentum s r m
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (mul_nonneg (norm_nonneg _) hD)
  intro x y hx hy
  change (inner ℂ (χ (K (χ x))) y).re ≤ _
  rw [← ContinuousLinearMap.adjoint_inner_right χ (K (χ x)) y,hχ,
    ← RCLike.re_eq_complex_re,inner_re_symm,RCLike.re_eq_complex_re]
  have he : inner ℂ (χ y) (K (χ x)) = Z * inner ℂ (axialTraceToZero r y) (W (axialTraceToZero m x)) := by
    rw [show K = finiteAxialHop α hα s r m from rfl,
      finiteAxialHop_layered_pairing α hα s r m A₀ hA₀ B hB hentry γ henv,
      hr,hm]
    congr 1
    simpa only [W,layeredShellBridge,ContinuousLinearMap.comp_apply,hQr] using
      ContinuousLinearMap.adjoint_inner_left Qr
        (fieldEntryCLM A₀ hA₀ 1 1 (firstChannelMultiplier γ (Qm (axialTraceToZero m x)))) (axialTraceToZero r y)
  rw [he]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hrn : ‖axialTraceToZero r y‖ ≤ 1 := by
    rw [axialTraceToZero_norm,← hy]
    exact axialL2Projection_norm_le _ _
  have hmn : ‖axialTraceToZero m x‖ ≤ 1 := by
    rw [axialTraceToZero_norm,← hx]
    exact axialL2Projection_norm_le _ _
  calc
    _ ≤ ‖axialTraceToZero r y‖*‖W (axialTraceToZero m x)‖ := norm_inner_le_norm _ _
    _ ≤ 1*(‖W‖*1) := mul_le_mul hrn
      ((W.le_opNorm _).trans (mul_le_mul_of_nonneg_left hmn (norm_nonneg W))) (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul,mul_one]; exact hmodel

/-- Summing individual compression bounds is valid for the actual finite
bridge operator. The edge budgets can vary with the axial displacement. -/
theorem finiteAxialBridge_compression_norm_le_of_sum
    (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (D : Finset (ℤ × ℤ))
    (χ : CellL2 →L[ℂ] CellL2) (C : ℤ × ℤ → ℝ)
    (hD : ∀ e ∈ D, ‖χ.comp ((finiteAxialHop α hα s e.2 e.1).comp χ)‖ ≤ C e) :
    ‖χ.comp ((finiteAxialBridge α hα s D).comp χ)‖ ≤ ∑ e ∈ D, C e := by
  have h : χ.comp ((finiteAxialBridge α hα s D).comp χ) =
      ∑ e ∈ D, χ.comp ((finiteAxialHop α hα s e.2 e.1).comp χ) := by
    ext f : 1
    simp only [finiteAxialBridge,ContinuousLinearMap.comp_apply,sum_apply,map_sum]
  rw [h]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hD)

end PeriodicAcoustic.Class38
