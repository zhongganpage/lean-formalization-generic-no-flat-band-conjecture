import PeriodicAcoustic.R068PacketDilation
import PeriodicAcoustic.R068PacketModulation
import Mathlib.Algebra.Order.Chebyshev

/-! A finite collection of chart-local packet error profiles yields the
squared L² residual required by the simultaneous spectral-label theorem. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic.Remark068

theorem scaledPacketEnvelope_integrable_norm_sq (μ : Measure LocalPlane)
    [μ.IsAddHaarMeasure] (χ : LocalPlane → ℂ) {r : ℝ} (hr : 0 < r) (a : LocalPlane)
    (hχ : Integrable (fun x => ‖χ x‖^2) μ) :
    Integrable (fun x => ‖scaledPacketEnvelope χ r a x‖^2) μ := by
  have h := (hχ.comp_smul (inv_ne_zero hr.ne')).comp_sub_right a
  simpa only [scaledPacketEnvelope,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hr.le),mul_pow] using h.const_mul ((r⁻¹)^2)

/-- A pointwise residual estimate by finitely many chart profiles, after
`r`-dilation, has the corresponding exact `r²` squared L² bound. -/
theorem packet_residual_integral_bound {ι : Type*} [Fintype ι]
    (μ : Measure LocalPlane) [μ.IsAddHaarMeasure]
    (φ : ι → LocalPlane → ℂ) (A : ι → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hφ : ∀ j, Integrable (fun x => ‖φ j x‖^2) μ)
    {r : ℝ} (hr : 0 < r) (a : LocalPlane) (residual : LocalPlane → ℂ)
    (hResidual : AEStronglyMeasurable residual μ)
    (hPoint : ∀ x, ‖residual x‖ ≤ r * ∑ j, A j * ‖scaledPacketEnvelope (φ j) r a x‖) :
    (∫ x, ‖residual x‖^2 ∂μ) ≤
      r^2 * (Fintype.card ι : ℝ) * ∑ j, (A j)^2 * (∫ x, ‖φ j x‖^2 ∂μ) := by
  let g (j : ι) (x : LocalPlane) := (A j)^2 * ‖scaledPacketEnvelope (φ j) r a x‖^2
  let G (x : LocalPlane) := r^2 * (Fintype.card ι : ℝ) * ∑ j, g j x
  have hg (j : ι) : Integrable (g j) μ :=
    (scaledPacketEnvelope_integrable_norm_sq μ (φ j) hr a (hφ j)).const_mul _
  have hG : Integrable G μ :=
    (integrable_finsetSum Finset.univ (fun j _ => hg j)).const_mul _
  have hPt (x : LocalPlane) : ‖residual x‖^2 ≤ G x := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.le
      (Finset.sum_nonneg fun j _ => mul_nonneg (hA j) (norm_nonneg _)))).mpr (hPoint x)
    rw [mul_pow] at hsq
    apply hsq.trans
    change _ ≤ (r^2 * (Fintype.card ι : ℝ)) * ∑ j, g j x
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j => A j * ‖scaledPacketEnvelope (φ j) r a x‖)
    simpa only [Finset.card_univ,mul_pow,g] using h
  have hI : Integrable (fun x => ‖residual x‖^2) μ := hG.mono'
    (hResidual.norm.pow 2) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg ‖residual x‖)]
      exact hPt x)
  have h := integral_mono hI hG hPt
  change _ ≤ ∫ x, (r^2 * (Fintype.card ι : ℝ)) * ∑ j, g j x ∂μ at h
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun j _ => hg j)] at h
  have he (j : ι) : (∫ x, g j x ∂μ) = (A j)^2 * (∫ x, ‖φ j x‖^2 ∂μ) := by
    dsimp only [g]
    rw [integral_const_mul,scaledPacketEnvelope_l2_sq μ (φ j) hr a]
  simpa only [he] using h

theorem semiclassicalMomentum_scaledEnvelope {r : ℝ} (hr : 0 < r) (a v : LocalPlane)
    (χ : LocalPlane → ℂ) (hχ : Differentiable ℝ χ) :
    semiclassicalMomentum (r^2) v (scaledPacketEnvelope χ r a) =
      fun x => (-Complex.I*(r : ℂ)) * scaledPacketEnvelope (fun y => fderiv ℝ χ y v) r a x := by
  funext x
  rw [semiclassicalMomentum,scaledPacketEnvelope_fderiv χ r a x v (hχ _)]
  rw [Complex.real_smul]
  have hn : ((r : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hn]

private theorem differentiable_scaledPacketEnvelope (χ : LocalPlane → ℂ)
    (r : ℝ) (a : LocalPlane) (hχ : Differentiable ℝ χ) :
    Differentiable ℝ (scaledPacketEnvelope χ r a) := by
  unfold scaledPacketEnvelope
  exact (hχ.comp ((differentiable_id.sub_const a).const_smul r⁻¹)).const_smul r⁻¹

theorem semiclassicalMomentum_scaledEnvelope_twice {r : ℝ} (hr : 0 < r)
    (a v w : LocalPlane) (χ : LocalPlane → ℂ) (hχ : Differentiable ℝ χ)
    (hχ' : Differentiable ℝ (fun y => fderiv ℝ χ y w)) :
    semiclassicalMomentum (r^2) v (semiclassicalMomentum (r^2) w (scaledPacketEnvelope χ r a)) =
      fun x => (-Complex.I*(r : ℂ))^2 *
        scaledPacketEnvelope (fun y => fderiv ℝ (fun z => fderiv ℝ χ z w) y v) r a x := by
  funext x
  rw [semiclassicalMomentum_scaledEnvelope hr a w χ hχ]
  let ψ (y : LocalPlane) := fderiv ℝ χ y w
  have hΨ := differentiable_scaledPacketEnvelope ψ r a hχ'
  change semiclassicalMomentum (r^2) v
    (fun y => (-Complex.I*(r : ℂ)) * scaledPacketEnvelope ψ r a y) x = _
  have hConst : semiclassicalMomentum (r^2) v
      (fun y => (-Complex.I*(r : ℂ)) * scaledPacketEnvelope ψ r a y) x =
        (-Complex.I*(r : ℂ)) * semiclassicalMomentum (r^2) v (scaledPacketEnvelope ψ r a) x := by
    unfold semiclassicalMomentum
    rw [fderiv_const_mul (hΨ x)]
    simp only [smul_apply,smul_eq_mul]
    ring
  rw [hConst,semiclassicalMomentum_scaledEnvelope hr a v ψ hχ',pow_two]
  change (-Complex.I*(r : ℂ)) * ((-Complex.I*(r : ℂ)) *
    scaledPacketEnvelope (fun y => fderiv ℝ ψ y v) r a x) = _
  ring

end PeriodicAcoustic.Remark068
