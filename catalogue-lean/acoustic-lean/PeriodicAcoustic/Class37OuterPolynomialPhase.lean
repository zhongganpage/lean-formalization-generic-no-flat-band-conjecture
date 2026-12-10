import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The phase derivative bound for the polynomial factor in the sharp
finite axial-degree cutoff. -/

noncomputable section

open Polynomial
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class37

/-- The contribution of one root to the logarithmic derivative has an
exact deficit controlled by the difference of the squared moduli. -/
theorem one_sub_two_re_div_sub (z r : ℂ) (h : z ≠ r) :
    1-2*(z/(z-r)).re = (Complex.normSq r-Complex.normSq z)/Complex.normSq (z-r) := by
  have hd : Complex.normSq (z-r) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr h)).ne'
  rw [Complex.div_re]
  field_simp [hd]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem twice_root_phase_le_one (z r : ℂ) (h : z ≠ r) (hnorm : ‖z‖ ≤ ‖r‖) :
    2*(z/(z-r)).re ≤ 1 := by
  apply sub_nonneg.mp
  rw [one_sub_two_re_div_sub z r h]
  exact div_nonneg (sub_nonneg.mpr (by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2)) (Complex.normSq_nonneg _)

/-- A polynomial given by its linear factors, with multiplicities. -/
def linearFactorPolynomial (roots : List ℂ) : ℂ[X] :=
  (roots.map (fun r => X-C r)).prod

private theorem linearFactorPolynomial_eval_ne_zero (roots : List ℂ) (z : ℂ)
    (hz : ∀ r ∈ roots, z ≠ r) : (linearFactorPolynomial roots).eval z ≠ 0 := by
  induction roots with
  | nil => simp [linearFactorPolynomial]
  | cons r roots ih =>
      simp only [linearFactorPolynomial,List.map_cons,List.prod_cons,eval_mul,eval_sub,eval_X,eval_C]
      exact mul_ne_zero (sub_ne_zero.mpr (hz r List.mem_cons_self))
        (ih (fun w hw => hz w (List.mem_cons_of_mem _ hw)))

private theorem linearFactorPolynomial_eval_derivative (roots : List ℂ) (z : ℂ)
    (hz : ∀ r ∈ roots, z ≠ r) :
    (linearFactorPolynomial roots).derivative.eval z =
      (linearFactorPolynomial roots).eval z * (roots.map (fun r => (z-r)⁻¹)).sum := by
  induction roots with
  | nil => simp [linearFactorPolynomial]
  | cons r roots ih =>
      have hP : linearFactorPolynomial (r::roots) = (X-C r)*linearFactorPolynomial roots := rfl
      rw [hP,derivative_mul,derivative_X_sub_C,eval_add,eval_mul,eval_mul,eval_one,
        eval_mul,eval_sub,eval_X,eval_C]
      rw [ih (fun w hw => hz w (List.mem_cons_of_mem _ hw))]
      simp only [List.map_cons,List.sum_cons,one_mul,mul_add]
      have hne : z-r ≠ 0 := sub_ne_zero.mpr (hz r List.mem_cons_self)
      have he : (z-r)*(linearFactorPolynomial roots).eval z*(z-r)⁻¹ =
          (linearFactorPolynomial roots).eval z := by
        rw [mul_right_comm,mul_inv_cancel₀ hne,one_mul]
      rw [he]
      ring

private theorem sum_logDerivative_bound (roots : List ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) (hroots : ∀ r ∈ roots, 1 < ‖r‖) :
    2*(roots.map (fun r => z/(z-r))).sum.re ≤ (roots.length : ℝ) := by
  induction roots with
  | nil => simp
  | cons r roots ih =>
      have hr := hroots r List.mem_cons_self
      have hnorm : ‖z‖ < ‖r‖ := by rw [hz]; exact hr
      have hne : z ≠ r := fun h => hnorm.ne (congrArg norm h)
      have h₁ := twice_root_phase_le_one z r hne hnorm.le
      have h₂ := ih (fun w hw => hroots w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons,List.sum_cons,Complex.add_re,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [h₁,h₂]

/-- The angular logarithmic derivative is the sum of its root terms. -/
theorem linearFactorPolynomial_angular_logDerivative (roots : List ℂ) (z : ℂ)
    (hn : ∀ r ∈ roots, z ≠ r) :
    z*(linearFactorPolynomial roots).derivative.eval z/(linearFactorPolynomial roots).eval z =
      (roots.map (fun r => z/(z-r))).sum := by
  have hp := linearFactorPolynomial_eval_ne_zero roots z hn
  have hsum : z*(roots.map (fun r => (z-r)⁻¹)).sum = (roots.map (fun r => z/(z-r))).sum := by
    clear hp hn
    induction roots with
    | nil => simp
    | cons r roots ih =>
        simp only [List.map_cons,List.sum_cons,mul_add,ih,div_eq_mul_inv]
  rw [linearFactorPolynomial_eval_derivative roots z hn]
  have h : z*((linearFactorPolynomial roots).eval z*(roots.map (fun r => (z-r)⁻¹)).sum)
      /(linearFactorPolynomial roots).eval z = z*(roots.map (fun r => (z-r)⁻¹)).sum := by
    rw [← mul_left_comm,div_eq_mul_inv,mul_right_comm _ _ ((linearFactorPolynomial roots).eval z)⁻¹,
      mul_inv_cancel₀ hp,one_mul]
  rw [h,hsum]

/-- With all roots outside the unit disk, the angular phase derivative
on the unit circle is at most pi times the polynomial degree. This
statement uses a logarithmic derivative and needs no branch of argument. -/
theorem linearFactorPolynomial_phase_derivative_le (roots : List ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) (hroots : ∀ r ∈ roots, 1 < ‖r‖) :
    2*Real.pi*(z*(linearFactorPolynomial roots).derivative.eval z/(linearFactorPolynomial roots).eval z).re ≤
      Real.pi*(roots.length : ℝ) := by
  rw [linearFactorPolynomial_angular_logDerivative roots z (fun r hr h =>
    (hroots r hr).ne' (h ▸ hz))]
  simpa only [mul_assoc,mul_comm 2 Real.pi] using
    mul_le_mul_of_nonneg_left (sum_logDerivative_bound roots z hz hroots) Real.pi_pos.le

/-- The phase derivative times the squared modulus of the factor is
the real pairing with its angular momentum. -/
theorem linearFactorPolynomial_phaseFlux_eq (roots : List ℂ) (z : ℂ)
    (hn : ∀ r ∈ roots, z ≠ r) :
    let p := linearFactorPolynomial roots
    (conj (p.eval z) * (((2*Real.pi : ℝ) : ℂ)*z*p.derivative.eval z)).re =
      (2*Real.pi*(z*p.derivative.eval z/p.eval z).re)*Complex.normSq (p.eval z) := by
  let p := linearFactorPolynomial roots
  let v := p.eval z
  let w := z*p.derivative.eval z
  have hv : v ≠ 0 := linearFactorPolynomial_eval_ne_zero roots z hn
  have he : conj v*(((2*Real.pi : ℝ) : ℂ)*z*p.derivative.eval z) =
      (((2*Real.pi*Complex.normSq v : ℝ)) : ℂ)*(w/v) := by
    rw [Complex.ofReal_mul (2*Real.pi) (Complex.normSq v),Complex.normSq_eq_conj_mul_self]
    dsimp only [w]
    field_simp [hv]
  change (conj v*(((2*Real.pi : ℝ) : ℂ)*z*p.derivative.eval z)).re =
    (2*Real.pi*(w/v).re)*Complex.normSq v
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- The same phase bound after multiplying by the squared modulus of
the factor, in the form appearing in the physical anticommutator. -/
theorem linearFactorPolynomial_phaseFlux_le (roots : List ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) (hroots : ∀ r ∈ roots, 1 < ‖r‖) :
    let p := linearFactorPolynomial roots
    (conj (p.eval z) * (((2*Real.pi : ℝ) : ℂ)*z*p.derivative.eval z)).re ≤
      (Real.pi*(roots.length : ℝ))*Complex.normSq (p.eval z) := by
  dsimp only
  rw [linearFactorPolynomial_phaseFlux_eq roots z (fun r hr h => (hroots r hr).ne' (h ▸ hz))]
  exact mul_le_mul_of_nonneg_right (linearFactorPolynomial_phase_derivative_le roots z hz hroots)
    (Complex.normSq_nonneg _)

end PeriodicAcoustic.Class37
