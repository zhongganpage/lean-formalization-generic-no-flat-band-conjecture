import PeriodicAcoustic.Class69ModalExtraction
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! The scalar coefficients act by actual multiplication on the axial
circle, including in each Fourier test. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem axialCoordinate_measurePreserving :
    MeasurePreserving (fun x : Cell => x 0) (volume : Measure Cell) (volume : Measure UnitAddCircle) := by
  simpa only [volume_pi] using
    (measurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure UnitAddCircle)) 0)

private def axialCircleLift : AxialCircleL2 →ₗᵢ[ℂ] CellL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Cell => x 0) axialCoordinate_measurePreserving

private theorem axialCircleLift_ae (u : AxialCircleL2) :
    ∀ᵐ x ∂(volume : Measure Cell), axialCircleLift u x = u (x 0) :=
  Lp.coeFn_compMeasurePreserving u axialCoordinate_measurePreserving

/-- Actual multiplication by a continuous real axial profile. -/
def axialCircleProfileMultiplier (a : C(UnitAddCircle,ℝ)) : AxialCircleL2 →L[ℂ] AxialCircleL2 :=
  axialCircleLift.toContinuousLinearMap.adjoint.comp
    ((potentialOperator (fun x : Cell => a (x 0))
      (continuous_boundedPotential (a.continuous.comp (continuous_apply 0)))).comp
      axialCircleLift.toContinuousLinearMap)

theorem axialCircleProfileMultiplier_ae (a : C(UnitAddCircle,ℝ)) (u : AxialCircleL2) :
    ∀ᵐ t ∂(volume : Measure UnitAddCircle),
      axialCircleProfileMultiplier a u t = (a t:ℂ)*u t := by
  let W := potentialOperator (fun x : Cell => a (x 0))
    (continuous_boundedPotential (a.continuous.comp (continuous_apply 0)))
  have hp : MemLp (fun t => (a t:ℂ)*u t) 2 (volume : Measure UnitAddCircle) := by
    apply (Lp.memLp u).of_le_mul ((Complex.continuous_ofReal.comp a.continuous).aestronglyMeasurable.mul
      (Lp.memLp u).1) (c := ‖a‖)
    exact Eventually.of_forall fun t => by
      change ‖(a t:ℂ)*u t‖ ≤ ‖a‖*‖u t‖
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm t) (norm_nonneg _)
  let v := hp.toLp _
  have hV : W (axialCircleLift u) = axialCircleLift v := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae (fun x : Cell => a (x 0)) _ (axialCircleLift u),
      axialCircleLift_ae u,axialCircleLift_ae v,
      axialCoordinate_measurePreserving.quasiMeasurePreserving.ae hp.coeFn_toLp] with x hx hu hv hv'
    rw [hx,hu,hv,hv']
  have h : axialCircleProfileMultiplier a u = v := by
    change axialCircleLift.toContinuousLinearMap.adjoint (W (axialCircleLift u)) = v
    rw [hV]
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact axialCircleLift.inner_map_map w v
  rw [h]
  exact hp.coeFn_toLp

theorem axialCircleProfileMultiplier_mode_coeff (a : C(UnitAddCircle,ℝ)) (c : ℂ) (r m : ℤ) :
    fourierCoeff (axialCircleProfileMultiplier a (c • fourierBasis m)) r =
      fourierCoeff (fun t => (a t:ℂ)) (r-m)*c := by
  have hAE : (fun t : UnitAddCircle =>
      fourier (-r) t • axialCircleProfileMultiplier a (c • fourierBasis m) t) =ᵐ[AddCircle.haarAddCircle]
      fun t => c*((fourier (-(r-m))) t • (a t:ℂ)) := by
    filter_upwards [axialCircleProfileMultiplier_ae a (c • fourierBasis m),
      Lp.coeFn_smul c (fourierBasis m : AxialCircleL2),
      coeFn_fourierLp (T := 1) 2 m] with t hv hsm hF
    rw [hv,hsm,Pi.smul_apply,coe_fourierBasis,hF,show -(r-m) = -r+m by omega,fourier_add]
    simp only [smul_eq_mul]
    ring
  unfold fourierCoeff
  rw [integral_congr_ae hAE,integral_const_mul,mul_comm]

end PeriodicAcoustic.Class69
