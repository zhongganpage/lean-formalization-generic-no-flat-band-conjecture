import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! The exact frozen transport and quadratic return of the constant optical layer. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.R088

def modeDivisor (r κ e n l : ℂ) : ℂ := 2*r*n+κ*e*l

def axialDerivativeCoeff (r κ e x n l f : ℂ) : ℂ :=
  κ*e*x*n*f / modeDivisor r κ e n l

def longitudinalDifferenceCoeff (r κ e x n l f : ℂ) : ℂ :=
  -2*r*x*n*f / modeDivisor r κ e n l

def phaseCoeff (r κ e x n l f : ℂ) : ℂ :=
  κ*e*x*f / ((2*Real.pi*Complex.I)*modeDivisor r κ e n l)

theorem cosine_product_four_modes (a s v : ℂ) :
    a*Complex.cos s*Complex.cos v =
      a/4*(Complex.exp (s*Complex.I)*Complex.exp (v*Complex.I) +
        Complex.exp (s*Complex.I)*Complex.exp (-v*Complex.I) +
        Complex.exp (-s*Complex.I)*Complex.exp (v*Complex.I) +
        Complex.exp (-s*Complex.I)*Complex.exp (-v*Complex.I)) := by
  rw [Complex.cos, Complex.cos]
  ring

theorem first_transport_mode (r κ e x n l f : ℂ)
    (h : modeDivisor r κ e n l ≠ 0) :
    (2*Real.pi*Complex.I) * modeDivisor r κ e n l * phaseCoeff r κ e x n l f = κ*e*x*f := by
  unfold phaseCoeff
  have ht : (2*Real.pi*Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [ht,h]

theorem phase_derivative_coefficients (r κ e x n l f : ℂ)
    (h : modeDivisor r κ e n l ≠ 0) :
    (2*Real.pi*Complex.I)*n * phaseCoeff r κ e x n l f = axialDerivativeCoeff r κ e x n l f ∧
    (2*Real.pi*Complex.I)*l * phaseCoeff r κ e x n l f - x*f =
      longitudinalDifferenceCoeff r κ e x n l f := by
  have ht : (2*Real.pi*Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  unfold phaseCoeff axialDerivativeCoeff longitudinalDifferenceCoeff
  constructor
  · field_simp [ht,h]
  · field_simp [ht,h]
    unfold modeDivisor
    ring

/-- The quadratic remainder of the physical old momenta consists precisely
of the two squared shifted derivatives. -/
theorem frozen_symbol_expansion (ε r A D x z κ f φS φv : ℂ) :
    (r+ε*φS)^2+A*x^2+D*(z+ε*κ*φv-ε*κ*x*f)^2 =
      r^2+A*x^2+D*z^2+
        ε*(2*r*φS+κ*(2*D*z)*(φv-x*f))+
        ε^2*(φS^2+D*κ^2*(φv-x*f)^2) := by ring

def quadraticMode (A D r κ e x n l f : ℂ) : ℂ :=
  -4*D*A*κ^2*x^4*n^2*f^2 / (modeDivisor r κ e n l)^2

/-- The zero Fourier coefficient of the squared first variation has this
summand for each mode, paired with its opposite mode. -/
theorem quadratic_from_opposite_coefficients (A D r κ x z n l f g : ℂ)
    (hroot : r^2 = -(A*x^2+D*z^2)) (hfg : f = g)
    (h : modeDivisor r κ (2*D*z) n l ≠ 0) :
    axialDerivativeCoeff r κ (2*D*z) x n l f *
        axialDerivativeCoeff r κ (2*D*z) x (-n) (-l) g +
      D*κ^2 * (longitudinalDifferenceCoeff r κ (2*D*z) x n l f *
        longitudinalDifferenceCoeff r κ (2*D*z) x (-n) (-l) g) =
      quadraticMode A D r κ (2*D*z) x n l f := by
  subst g
  have hneg : modeDivisor r κ (2*D*z) (-n) (-l) =
      -modeDivisor r κ (2*D*z) n l := by unfold modeDivisor; ring
  unfold axialDerivativeCoeff longitudinalDifferenceCoeff quadraticMode
  rw [hneg]
  field_simp [h]
  linear_combination (4*D*κ^2*x^2*n^2*f^2) * hroot

theorem quadraticMode_opposite (A D r κ e x n l f : ℂ) :
    quadraticMode A D r κ e x (-n) (-l) f = quadraticMode A D r κ e x n l f := by
  have hneg : modeDivisor r κ e (-n) (-l) = -modeDivisor r κ e n l := by
    unfold modeDivisor
    ring
  simp [quadraticMode,hneg]

private theorem factored_modeDivisor (r κ e m l : ℂ) (hr : r ≠ 0) (hm : m ≠ 0) :
    modeDivisor r κ e m l = (2*r*m)*(1+κ*e/(2*r)/m*l) := by
  unfold modeDivisor
  field_simp [hr,hm]

private theorem one_signed_tone (A D r κ e x m a l : ℂ) (hr : r ≠ 0) (hm : m ≠ 0) :
    quadraticMode A D r κ e x m l (a/4) =
      (-D*A*κ^2*x^4/(16*r^2))*a^2*((1+κ*e/(2*r)/m*l)^2)⁻¹ := by
  have hcoef : (-4*D*A*κ^2*x^4*m^2*(a/4)^2)/(2*r*m)^2 =
       (-D*A*κ^2*x^4/(16*r^2))*a^2 := by
    field_simp [hr,hm]
    ring
  rw [quadraticMode, factored_modeDivisor _ _ _ _ _ hr hm, mul_pow,
    div_mul_eq_div_mul_one_div, one_div, hcoef]

theorem four_tone_mode_quadratic (A D r κ e x m a : ℂ) (hr : r ≠ 0) (hm : m ≠ 0) :
    quadraticMode A D r κ e x m 1 (a/4) +
      quadraticMode A D r κ e x m (-1) (a/4) +
      quadraticMode A D r κ e x (-m) 1 (a/4) +
      quadraticMode A D r κ e x (-m) (-1) (a/4) =
    (-D*A*κ^2*x^4/(8*r^2))*a^2 *
      (((1+κ*e/(2*r)/m)^2)⁻¹+((1-κ*e/(2*r)/m)^2)⁻¹) := by
  rw [show quadraticMode A D r κ e x (-m) 1 (a/4) =
      quadraticMode A D r κ e x m (-1) (a/4) by
        simpa only [neg_neg] using quadraticMode_opposite A D r κ e x m (-1) (a/4),
    quadraticMode_opposite]
  have hp := one_signed_tone A D r κ e x m a 1 hr hm
  rw [mul_one] at hp
  have hn := one_signed_tone A D r κ e x m a (-1) hr hm
  rw [mul_neg_one, ← sub_eq_add_neg] at hn
  rw [hp,hn]
  have hnorm : -D*A*κ^2*x^4/(8*r^2) = 2*(-D*A*κ^2*x^4/(16*r^2)) := by
    field_simp [hr]
    ring
  rw [hnorm]
  ring

theorem evanescent_quadratic_mode (A D t κ v x n l f : ℝ) :
    quadraticMode A D (Complex.I*t) κ (Complex.I*v) x n l f =
      ((4*D*A*κ^2*x^4*n^2*f^2/(2*t*n+κ*v*l)^2 : ℝ) : ℂ) := by
  have h : modeDivisor (Complex.I*t) κ (Complex.I*v) n l =
      Complex.I*(2*t*n+κ*v*l) := by unfold modeDivisor; ring
  rw [quadraticMode,h,mul_pow,Complex.I_sq]
  push_cast
  rw [neg_one_mul, div_neg]
  ring

theorem evanescent_quadratic_strict (A D t κ v x n l f : ℝ)
    (hA : 0 < A) (hD : 0 < D) (hκ : κ ≠ 0) (hx : x ≠ 0) (hn : n ≠ 0) (hf : f ≠ 0)
    (hd : 2*t*n+κ*v*l ≠ 0) :
    0 < (quadraticMode A D (Complex.I*t) κ (Complex.I*v) x n l f).re := by
  rw [evanescent_quadratic_mode, Complex.ofReal_re]
  positivity

/-- Differentiating the ratio on any nonturning root branch gives the
nonzero derivative used to recover the individual tone squares. -/
theorem root_ratio_derivative (A D x : ℂ) (r : ℂ → ℂ) (z : ℂ)
    (hr : r z ≠ 0) (hroot : (r z)^2 = -(A*x^2+D*z^2))
    (hderiv : HasDerivAt r (-D*z/r z) z) :
    HasDerivAt (fun w => w/r w) (-A*x^2/(r z)^3) z := by
  have h := (hasDerivAt_id z).div hderiv hr
  change HasDerivAt (fun w => w/r w) ((1*r z-z*(-D*z/r z))/(r z)^2) z at h
  convert h using 1
  field_simp [hr]
  linear_combination -hroot

end PeriodicAcoustic.R088
