import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The joint-divisor tilt derivative is the real directional second
derivative, with a controlled error for the finite momentum step. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem hasDerivAt_along_realLine {F : H → ℂ} {x d : H} {L : H →L[ℂ] ℂ}
    (hF : HasFDerivAt F L x) :
    HasDerivAt (fun t : ℝ => F (x+(t : ℂ) • d)) (L d) 0 := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  let _ : IsScalarTower ℝ ℂ H := ⟨fun a b u => by
    change (((a : ℂ)*b) • u : H) = (a : ℂ) • (b • u)
    exact mul_smul _ _ _⟩
  have hOf : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := by
    simpa only [id_eq,Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hLine : HasDerivAt (fun t : ℝ => x+(t : ℂ) • d) d 0 := by
    simpa only [one_smul] using (hOf.smul_const d).const_add x
  exact (hF.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hLine (by simp)

/-- Cauchy-Riemann in a single momentum direction. An imaginary tilt
differentiates the imaginary component into the real derivative. -/
theorem hasDerivAt_imaginaryTilt_im {F : H → ℂ} {x d : H} {L : H →L[ℂ] ℂ}
    (hF : HasFDerivAt F L x) :
    HasDerivAt (fun s : ℝ => (F (x+(s : ℂ) • (Complex.I • d))).im) (L d).re 0 := by
  have hTilt := hasDerivAt_along_realLine (d := Complex.I • d) hF
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hTilt
  rw [show Complex.imCLM (L (Complex.I • d)) = (L d).re by
    simp only [map_smul,smul_eq_mul,Complex.imCLM_apply,
      Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]] at hIm
  exact hIm

/-- Applied to the directional derivative of the optical norm, the
imaginary tilt gives the real mixed second derivative. -/
theorem hasDerivAt_opticalDivisor_imaginaryTilt {U : Set H} {F : H → ℂ}
    (hF : AnalyticOnNhd ℂ F U) {x : H} (hx : x ∈ U) (g d : H) :
    HasDerivAt (fun s : ℝ => (fderiv ℂ F (x+(s : ℂ) • (Complex.I • d)) g).im)
      (fderiv ℂ (fun y => fderiv ℂ F y g) x d).re 0 := by
  have hD : AnalyticAt ℂ (fun y => fderiv ℂ F y g) x :=
    ((ContinuousLinearMap.apply ℂ ℂ g).analyticAt _).comp (hF.fderiv x hx)
  exact hasDerivAt_imaginaryTilt_im hD.differentiableAt.hasFDerivAt

/-- A finite momentum difference quotient approximates the exact
directional derivative, with uniform first-order error from the
variation of the derivative on the connecting segment. -/
theorem norm_opticalDifferenceQuotient_sub_le {V : Set H} (hV : Convex ℝ V)
    {F : H → ℂ} (hF : ∀ y ∈ V, DifferentiableAt ℂ F y)
    {x d : H} (hx : x ∈ V) {h C : ℝ} (hh : 0 < h) {L : H →L[ℂ] ℂ}
    (hy : x-(h : ℂ) • d ∈ V)
    (hBound : ∀ y ∈ V, ‖fderiv ℂ F y-L‖ ≤ C*h*‖d‖) :
    ‖(F x-F (x-(h : ℂ) • d))/(h : ℂ)-L d‖ ≤ C*h*‖d‖^2 := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he := hV.norm_image_sub_le_of_norm_fderiv_le' hF hBound hy hx
  rw [sub_sub_cancel,map_smul,smul_eq_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hh] at he
  rw [show (F x-F (x-(h : ℂ) • d))/(h : ℂ)-L d =
      (F x-F (x-(h : ℂ) • d)-(h : ℂ)*L d)/(h : ℂ) by field_simp [hh'],
      norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  apply (div_le_iff₀ hh).mpr
  simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using he

end PeriodicAcoustic.Class20
