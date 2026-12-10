import PeriodicAcoustic.R068CanonicalPoisson
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! Exact planar L² normalization and first derivative scaling of a
localized bump used in a semiclassical packet. -/

noncomputable section

open MeasureTheory

namespace PeriodicAcoustic.Remark068

variable (μ : Measure LocalPlane) [μ.IsAddHaarMeasure]

def scaledPacketEnvelope (χ : LocalPlane → ℂ) (r : ℝ) (a x : LocalPlane) : ℂ :=
  r⁻¹ • χ (r⁻¹ • (x-a))

theorem scaledPacketEnvelope_l2_sq (χ : LocalPlane → ℂ) {r : ℝ} (hr : 0 < r)
    (a : LocalPlane) :
    (∫ x, ‖scaledPacketEnvelope χ r a x‖^2 ∂μ) = ∫ x, ‖χ x‖^2 ∂μ := by
  let f (x : LocalPlane) : ℝ := ‖χ x‖^2
  change (∫ x, ‖r⁻¹ • χ (r⁻¹ • (x-a))‖^2 ∂μ) = ∫ x, f x ∂μ
  have hAt (x : LocalPlane) : ‖r⁻¹ • χ (r⁻¹ • (x-a))‖^2 =
      (r⁻¹)^2 * f (r⁻¹ • (x-a)) := by
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),mul_pow,f]
  simp_rw [hAt]
  rw [integral_const_mul]
  have hTrans : (∫ x : LocalPlane, f (r⁻¹ • (x-a)) ∂μ) = ∫ x, f (r⁻¹ • x) ∂μ :=
    integral_sub_right_eq_self (μ := μ) (fun x : LocalPlane => f (r⁻¹ • x)) a
  rw [hTrans, Measure.integral_comp_inv_smul_of_nonneg μ f hr.le]
  have hDim : Module.finrank ℝ LocalPlane = 2 := by
    norm_num [LocalPlane,Module.finrank_prod]
  rw [hDim,smul_eq_mul,← mul_assoc,← mul_pow,inv_mul_cancel₀ hr.ne',one_pow,one_mul]

theorem scaledPacketEnvelope_fderiv (χ : LocalPlane → ℂ) (r : ℝ) (a x v : LocalPlane)
    (hχ : DifferentiableAt ℝ χ (r⁻¹ • (x-a))) :
    fderiv ℝ (scaledPacketEnvelope χ r a) x v =
      r⁻¹ • scaledPacketEnvelope (fun y => fderiv ℝ χ y v) r a x := by
  have hMap : HasFDerivAt (fun y : LocalPlane => r⁻¹ • (y-a))
      (r⁻¹ • ContinuousLinearMap.id ℝ LocalPlane) x := by
    exact ((hasFDerivAt_id x).sub_const a).const_smul (r⁻¹)
  have h := (hχ.hasFDerivAt.comp x hMap).const_smul r⁻¹
  change HasFDerivAt (scaledPacketEnvelope χ r a) _ x at h
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul,scaledPacketEnvelope]

theorem scaledPacketEnvelope_derivative_l2_sq (χ : LocalPlane → ℂ) {r : ℝ}
    (hr : 0 < r) (a v : LocalPlane) (hχ : Differentiable ℝ χ) :
    (∫ x, ‖fderiv ℝ (scaledPacketEnvelope χ r a) x v‖^2 ∂μ) =
      (r⁻¹)^2 * (∫ x, ‖fderiv ℝ χ x v‖^2 ∂μ) := by
  simp_rw [scaledPacketEnvelope_fderiv χ r a _ v (hχ _),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hr.le),mul_pow]
  rw [integral_const_mul,scaledPacketEnvelope_l2_sq μ _ hr a]

end PeriodicAcoustic.Remark068
