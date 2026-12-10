import PeriodicAcoustic.Class51SidePhaseTransfer
import PeriodicAcoustic.InertiaBracket

/-! A one-dimensional negative trial and a positive comparison on the
kernel of one observation suffice for the fixed Class 51 fibre. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class51

open Class49

attribute [local instance] circleHaarMeasureSpace

private theorem sidePhase_residual_quadratic (E : ℝ) (x : formGraph 0) :
    (inner ℂ x (formPencil tensor.field tensor.boundedField E sidePhase x)).re =
      (weakForm tensor.field (fibreChart sidePhase x) (fibreChart sidePhase x)).re -
        E*‖formGraphValue 0 x‖^2 := by
  rw [inner_formPencil_physical, ← chart_apply]
  have hm : (inner ℂ (formGraphValue 0 x) (formGraphValue 0 x)).re =
      ‖formGraphValue 0 x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hm]

/-- The mean-zero comparison only needs positivity at the right endpoint
after removing one scalar observation. A strict trial bound at the left
endpoint then excludes a weak eigenvector throughout the interval. -/
theorem sidePhase_not_present_Class51_of_trial_and_observation
    (O : formGraph 0 →ₗ[ℂ] ℂ) (v : FormVector sidePhase) (hv : ZeroAxialMean v.val)
    (hTrial : (weakForm tensor.field v v).re < ((473/100 : ℝ)*Real.pi^2)*‖v.val‖^2)
    (hPositive : ∀ x : formGraph 0, ZeroAxialMean (formGraphValue 0 x) → x ≠ 0 →
      O x = 0 → ((19/4 : ℝ)*Real.pi^2)*‖formGraphValue 0 x‖^2 <
        (weakForm tensor.field (fibreChart sidePhase x) (fibreChart sidePhase x)).re) :
    ∀ E ∈ Icc ((473/100 : ℝ)*Real.pi^2) ((19/4 : ℝ)*Real.pi^2),
      ¬ Present tensor.field sidePhase E := by
  apply sidePhase_not_present_Class51_of_meanZero
  intro E hE u hu hu' hw
  let x := (fibreChart sidePhase).symm u
  let y := (fibreChart sidePhase).symm v
  let T := formPencil tensor.field tensor.boundedField E sidePhase
  have hxChart : fibreChart sidePhase x = u := (fibreChart sidePhase).apply_symm_apply u
  have hyChart : fibreChart sidePhase y = v := (fibreChart sidePhase).apply_symm_apply v
  have hxVal : formGraphValue 0 x = u.val := by rw [← chart_value, hxChart]
  have hyVal : formGraphValue 0 y = v.val := by rw [← chart_value, hyChart]
  have hx : x ≠ 0 := by
    intro h
    apply hu'
    rw [← hxVal, h, map_zero]
  have hxT : T x = 0 := by
    apply ext_inner_left ℂ
    intro z
    change inner ℂ z (formPencil tensor.field tensor.boundedField E sidePhase x) =
      inner ℂ z (0 : formGraph 0)
    rw [inner_formPencil_physical, ← chart_apply, ← chart_apply, hxChart, hw,
      chart_value, hxVal, sub_self, inner_zero_right]
  have hNeg : (inner ℂ y (T y)).re < 0 := by
    change (inner ℂ y (formPencil tensor.field tensor.boundedField E sidePhase y)).re < 0
    rw [sidePhase_residual_quadratic, hyChart, hyVal]
    linarith only [hTrial, mul_le_mul_of_nonneg_right hE.1 (sq_nonneg ‖v.val‖)]
  have hPos (w : formGraph 0) (hwMean : ZeroAxialMean (formGraphValue 0 w))
      (hw' : w ≠ 0) (hOw : O w = 0) : 0 < (inner ℂ w (T w)).re := by
    change 0 < (inner ℂ w (formPencil tensor.field tensor.boundedField E sidePhase w)).re
    rw [sidePhase_residual_quadratic]
    linarith only [hPositive w hwMean hw' hOw,
      mul_le_mul_of_nonneg_right hE.2 (sq_nonneg ‖formGraphValue 0 w‖)]
  have hOx : O x ≠ 0 := by
    intro h
    have hp := hPos x (hxVal ▸ hu) hx h
    rw [hxT, inner_zero_right, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  let c := O y/O x
  let z := y-c • x
  have hzMean : ZeroAxialMean (formGraphValue 0 z) := by
    intro n hn
    simp only [z, map_sub, map_smul, ← mFourierBasis_repr, lp.coeFn_sub,
      Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
    rw [mFourierBasis_repr, mFourierBasis_repr, hxVal, hyVal, hu n hn, hv n hn,
      smul_zero, sub_zero]
  have hOz : O z = 0 := by
    simp only [z, c, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hOx, sub_self]
  have hcCross : inner ℂ (c • x) (T y) = 0 := by
    have hs := Inertia.formPencil_symmetric tensor.field tensor.boundedField
      tensor.field_symmetric E sidePhase (c • x) y
    change inner ℂ (T (c • x)) y = inner ℂ (c • x) (T y) at hs
    rw [← hs, map_smul, hxT, smul_zero, inner_zero_left]
  have hSame : (inner ℂ z (T z)).re = (inner ℂ y (T y)).re := by
    simp only [z, map_sub, map_smul, hxT, smul_zero, sub_zero, inner_sub_left,
      hcCross]
  have hz : z ≠ 0 := by
    intro h
    rw [h, inner_zero_left, Complex.zero_re] at hSame
    exact (not_lt_of_ge hSame.le) hNeg
  exact (not_lt_of_ge (hSame ▸ (hPos z hzMean hz hOz).le)) hNeg

end PeriodicAcoustic.Class51
