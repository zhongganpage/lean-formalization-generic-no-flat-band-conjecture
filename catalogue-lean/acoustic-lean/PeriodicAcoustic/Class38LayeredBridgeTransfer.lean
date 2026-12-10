import PeriodicAcoustic.Class38PaddedBridgeCompression
import PeriodicAcoustic.Class38LayeredPhysicalBridgeError
import PeriodicAcoustic.Class38LayeredPhysicalBridgeAdjoint
import PeriodicAcoustic.Class38LayeredPhysicalBridgeSum

/-! A separable envelope estimate on the padded shells gives the physical
degree-two bridge bound, including a uniform envelope error. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

theorem degreeTwoPaddedShell_layered_compression_le
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (A : Field) (hA : BoundedField A) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A x 1 1 = B (x 2)) (γ : C(UnitAddCircle, ℂ))
    (Q : ℤ → CellL2 →L[ℂ] CellL2)
    (hQadj : ∀ r, (Q r).adjoint = Q r) (hQnorm : ∀ r, ‖Q r‖ ≤ 1)
    (hQzero : ∀ r f, axialL2Projection 0 (Q r f) = Q r f)
    {D ε : ℝ} (hD : 0 ≤ D) (hε₀ : 0 ≤ ε)
    (hε : ∀ y : TransverseCell, ‖axialSliceFourierCoeff α y 2-(B (y 1) : ℂ)*γ (y 0)‖ ≤ ε)
    (hmodel : ‖layeredShellBridge (Q 1) (Q (-1)) (fieldEntryCLM A hA 1 1) γ‖ ≤ D) :
    let χ := degreeTwoPaddedShellProjection (Q 1) (Q (-1))
    ‖χ.comp ((degreeTwoAxialBridge α hα τ).comp χ)‖ ≤ ((2*Real.pi)^2+τ^2)*(D+ε) := by
  dsimp only
  let χ := degreeTwoPaddedShellProjection (Q 1) (Q (-1))
  let K := degreeTwoAxialBridge α hα τ
  let W := layeredShellBridge (Q 1) (Q (-1)) (fieldEntryCLM A hA 1 1) γ
  let S := (2*Real.pi)^2+τ^2
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  apply degreeTwoPaddedShell_compression_opNorm_le_of_cross α hα τ (Q 1) (Q (-1))
    (hQadj 1) (hQadj (-1)) (degreeTwoAxialBridge_adjoint α hα τ) (by positivity)
  intro f g
  change ‖inner ℂ (axialL2Projection 1 (χ f)) (K (axialL2Projection (-1) (χ g)))‖ ≤ _
  have hrow (r : ℤ) (hr : r = -1 ∨ r = 1) (v : CellL2) :
      ‖axialL2Projection r (χ v)‖ ≤ ‖axialL2Projection r v‖ := by
    rw [show χ = degreeTwoPaddedShellProjection (Q 1) (Q (-1)) from rfl,
      axialL2Projection_degreeTwoPaddedShellProjection Q hr]
    calc
      _ ≤ ‖Q r (axialTraceToZero r v)‖ := axialTraceToZero_adjoint_norm_le _ _
      _ ≤ ‖Q r‖*‖axialL2Projection r v‖ := by
        rw [← axialTraceToZero_norm r v]
        exact (Q r).le_opNorm _
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hQnorm r) (norm_nonneg (axialL2Projection r v))
  have herr := degreeTwoAxialBridge_layered_separable_plus_minus_error α hα τ A hA B hB hentry
    γ γ.continuous (firstChannelMultiplier γ) (firstChannelMultiplier_ae γ) hε (χ f) (χ g)
  rw [← axialTraceToZero_eq_transverseSectorForcing,← axialTraceToZero_eq_transverseSectorForcing,
    show χ = degreeTwoPaddedShellProjection (Q 1) (Q (-1)) from rfl,
    axialTraceToZero_degreeTwoPaddedShellProjection Q (Or.inr rfl) (hQzero 1),
    axialTraceToZero_degreeTwoPaddedShellProjection Q (Or.inl rfl) (hQzero (-1))] at herr
  have hp : inner ℂ (Q 1 (axialTraceToZero 1 f))
      (fieldEntryCLM A hA 1 1 (firstChannelMultiplier γ (Q (-1) (axialTraceToZero (-1) g)))) =
      inner ℂ (axialTraceToZero 1 f) (W (axialTraceToZero (-1) g)) := by
    simpa only [W,layeredShellBridge,ContinuousLinearMap.comp_apply,hQadj 1] using
      ContinuousLinearMap.adjoint_inner_left (Q 1)
        (fieldEntryCLM A hA 1 1 (firstChannelMultiplier γ (Q (-1) (axialTraceToZero (-1) g))))
        (axialTraceToZero 1 f)
  rw [hp] at herr
  let model := (-(S : ℂ))*inner ℂ (axialTraceToZero 1 f) (W (axialTraceToZero (-1) g))
  have hm : ‖model‖ ≤ (S*D)*‖axialL2Projection 1 f‖*‖axialL2Projection (-1) g‖ := by
    have hn := (W.le_opNorm (axialTraceToZero (-1) g)).trans
      (mul_le_mul_of_nonneg_right hmodel (norm_nonneg _))
    rw [axialTraceToZero_norm] at hn
    dsimp only [model]
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS]
    calc
      _ ≤ S*(‖axialTraceToZero 1 f‖*‖W (axialTraceToZero (-1) g)‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hS
      _ ≤ S*(‖axialL2Projection 1 f‖*(D*‖axialL2Projection (-1) g‖)) := by
        rw [axialTraceToZero_norm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hS
      _ = _ := by ring
  let actual := inner ℂ (axialL2Projection 1 (χ f)) (K (axialL2Projection (-1) (χ g)))
  have he : ‖actual-model‖ ≤ (S*ε)*‖axialL2Projection 1 f‖*‖axialL2Projection (-1) g‖ := by
    refine herr.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hrow 1 (Or.inr rfl) f) (mul_nonneg hS hε₀))
      (hrow (-1) (Or.inl rfl) g) (norm_nonneg _) (by positivity)
  change ‖actual‖ ≤ _
  calc
    _ = ‖(actual-model)+model‖ := by rw [sub_add_cancel]
    _ ≤ ‖actual-model‖+‖model‖ := norm_add_le _ _
    _ ≤ _ := add_le_add he hm
    _ = _ := by ring

end PeriodicAcoustic.Class38
