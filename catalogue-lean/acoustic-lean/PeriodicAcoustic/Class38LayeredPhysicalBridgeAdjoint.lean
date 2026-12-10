import PeriodicAcoustic.Class38DegreeTwoBridge

/-! The physical degree-two crossing operator is self-adjoint. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem degreeTwoAxialBridge_isSelfAdjoint (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ) :
    IsSelfAdjoint (degreeTwoAxialBridge α hα τ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  let T := axialProfileMultiplier α hα
  have hT (u v : CellL2) : inner ℂ (T u) v = inner ℂ u (T v) := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 u,
      fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 v] with x hu hv
    change T u x = (α x : ℂ)*u x at hu
    change T v x = (α x : ℂ)*v x at hv
    simp only [RCLike.inner_apply,hu,hv,map_mul,Complex.conj_ofReal]
    ring
  have hhop (r m : ℤ) : inner ℂ (axialL2Projection r (T (axialL2Projection m f))) g =
      inner ℂ f (axialL2Projection m (T (axialL2Projection r g))) := by
    rw [axialL2Projection_inner,hT,axialL2Projection_inner]
  change inner ℂ (degreeTwoAxialBridge α hα τ f) g = inner ℂ f (degreeTwoAxialBridge α hα τ g)
  simp only [degreeTwoAxialBridge,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    inner_smul_right,inner_smul_left,inner_add_left,inner_add_right,map_neg,Complex.conj_ofReal]
  change (-(((2*Real.pi)^2+τ^2 : ℝ) : ℂ)) *
    (inner ℂ (axialL2Projection 1 (T (axialL2Projection (-1) f))) g +
      inner ℂ (axialL2Projection (-1) (T (axialL2Projection 1 f))) g) =
    (-(((2*Real.pi)^2+τ^2 : ℝ) : ℂ)) *
    (inner ℂ f (axialL2Projection 1 (T (axialL2Projection (-1) g))) +
      inner ℂ f (axialL2Projection (-1) (T (axialL2Projection 1 g))))
  rw [hhop 1 (-1),hhop (-1) 1]
  congr 1
  exact add_comm _ _

theorem degreeTwoAxialBridge_adjoint (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ) :
    (degreeTwoAxialBridge α hα τ).adjoint = degreeTwoAxialBridge α hα τ :=
  degreeTwoAxialBridge_isSelfAdjoint α hα τ

end PeriodicAcoustic.Class38
