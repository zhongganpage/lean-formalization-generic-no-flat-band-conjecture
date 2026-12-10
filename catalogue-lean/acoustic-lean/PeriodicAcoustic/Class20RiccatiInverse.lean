import PeriodicAcoustic.Class20ComplexContourInverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Uniform inverse of the actual linearized Riccati expression
on a positive complex axial collar. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def riccatiCoefficient (h : ℝ) (v : H → ℂ) (x : H) : ℂ :=
  ((2/h : ℝ) : ℂ) * v x

private def riccatiForce (h : ℝ) (f : H → ℂ) (x : H) : ℂ :=
  ((1/h : ℝ) : ℂ) * f x

/-- Inverse of the linearized expression h ∂ₜ − 2v, using one axial
period of its integrating-factor kernel. -/
def linearizedRiccatiInverse (h : ℝ) (d : H) (v f : H → ℂ) : H → ℂ :=
  complexPeriodicFirstOrderInverse d (riccatiCoefficient h v) (riccatiForce h f)

omit [NormedAddCommGroup H] [NormedSpace ℂ H] in
private theorem riccatiCoefficient_re_ge {h c : ℝ} (hh : 0 < h) {v : H → ℂ} {x : H}
    (hx : c ≤ (v x).re) : 2*c/h ≤ (riccatiCoefficient h v x).re := by
  rw [riccatiCoefficient, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    2*c/h = (2/h)*c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (div_nonneg (by norm_num) hh.le)

/-- The norm of the inverse is bounded independently of the semiclassical
scale by the positive lower bound on the real part of the reference root. -/
theorem norm_linearizedRiccatiInverse_le
    {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {v f : H → ℂ} (hv : ContinuousOn v U) {c M h : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (hh : 0 < h) (hRe : ∀ x ∈ U, c ≤ (v x).re)
    (hF : ∀ x ∈ U, ‖f x‖ ≤ M) :
    ‖linearizedRiccatiInverse h d v f x‖ ≤ M/(2*c) := by
  have hA : ContinuousOn (riccatiCoefficient h v) U := continuousOn_const.mul hv
  have hR (y : H) (hy : y ∈ U) : ‖riccatiForce h f y‖ ≤ M/h := by
    rw [riccatiForce, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one hh.le)]
    exact (mul_le_mul_of_nonneg_left (hF y hy) (div_nonneg zero_le_one hh.le)).trans_eq (by ring)
  have hN := norm_complexPeriodicFirstOrderInverse_le hx hShift hA
    (c := 2*c/h) (M := M/h) (by positivity) (div_nonneg hM hh.le)
    (fun y hy => riccatiCoefficient_re_ge hh (hRe y hy)) hR
  calc
    _ ≤ (M/h)/(2*c/h) := hN
    _ = _ := by field_simp

theorem differentiableOn_linearizedRiccatiInverse [ProperSpace H]
    {U : Set H} (hU : IsOpen U) (d : H)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {v f : H → ℂ} (hv : AnalyticOnNhd ℂ v U) (hf : AnalyticOnNhd ℂ f U)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hRe : ∀ x ∈ U, c ≤ (v x).re) :
    DifferentiableOn ℂ (linearizedRiccatiInverse h d v f) U := by
  have hA : AnalyticOnNhd ℂ (riccatiCoefficient h v) U := analyticOnNhd_const.mul hv
  have hF : AnalyticOnNhd ℂ (riccatiForce h f) U := analyticOnNhd_const.mul hf
  exact differentiableOn_complexPeriodicFirstOrderInverse_of_pos_re hU d hShift
    hA.differentiableOn.continuousOn hF.differentiableOn.continuousOn
    hA.fderiv.differentiableOn.continuousOn hF.fderiv.differentiableOn.continuousOn
    (fun x hx => (hA x hx).differentiableAt.hasFDerivAt)
    (fun x hx => (hF x hx).differentiableAt.hasFDerivAt)
    (c := 2*c/h) (by positivity) (fun x hx => riccatiCoefficient_re_ge hh (hRe x hx))

theorem linearizedRiccatiInverse_solves
    {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {v f : H → ℂ} (hv : ContinuousOn v U) (hf : ContinuousOn f U)
    (hvP : ∀ x ∈ U, v (x+d) = v x) (hfP : ∀ x ∈ U, f (x+d) = f x)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hRe : ∀ x ∈ U, c ≤ (v x).re) (t : ℝ) :
    (h : ℂ) * deriv (fun s : ℝ => linearizedRiccatiInverse h d v f (x + (s : ℂ) • d)) t -
        2 * v (x + (t : ℂ) • d) * linearizedRiccatiInverse h d v f (x + (t : ℂ) • d) =
      f (x + (t : ℂ) • d) := by
  have hA : ContinuousOn (riccatiCoefficient h v) U := continuousOn_const.mul hv
  have hF : ContinuousOn (riccatiForce h f) U := continuousOn_const.mul hf
  have hAP (y : H) (hy : y ∈ U) : riccatiCoefficient h v (y+d) = riccatiCoefficient h v y := by
    simp only [riccatiCoefficient, hvP y hy]
  have hFP (y : H) (hy : y ∈ U) : riccatiForce h f (y+d) = riccatiForce h f y := by
    simp only [riccatiForce, hfP y hy]
  have hDeriv := hasDerivAt_horizontal_complexPeriodicFirstOrderInverse hx hShift hA hF hAP hFP
    (c := 2*c/h) (by positivity) (fun y hy => riccatiCoefficient_re_ge hh (hRe y hy)) t
  rw [linearizedRiccatiInverse, hDeriv.deriv]
  simp only [riccatiCoefficient, riccatiForce]
  push_cast
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp [hn]
  ring

end PeriodicAcoustic.Class20
