import PeriodicAcoustic.Class66MatchedHeight
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions

/-! Uniform pointwise control of the analytic primitive-cell perturbation. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class70

theorem primitiveMatchedFactor_re (N : ℕ) (z : ℂ) :
    (1+(((N : ℝ)^2 : ℝ) : ℂ)*z).re = 1+(N : ℝ)^2*z.re := by
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem primitiveMatchedFactor_ne_zero (N : ℕ) (z : ℂ) (hz : 0 ≤ z.re) :
    1+(((N : ℝ)^2 : ℝ) : ℂ)*z ≠ 0 := by
  have h : 0 < (1+(((N : ℝ)^2 : ℝ) : ℂ)*z).re := by
    rw [primitiveMatchedFactor_re]
    positivity
  intro he
  rw [he,Complex.zero_re] at h
  exact (lt_irrefl 0) h

/-- The axial deviation on a zero-free complex strip is uniformly
bounded by the inverse of the primitive scaling times the real floor. -/
theorem norm_primitiveMatchedCorrection_le (N : ℕ) (hN : 0 < N)
    (z : ℂ) (a : ℝ) (ha : 0 < a) (hz : a ≤ z.re) :
    ‖(1+(((N : ℝ)^2 : ℝ) : ℂ)*z)⁻¹‖ ≤ ((N : ℝ)^2*a)⁻¹ := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hFloor : 0 < (N : ℝ)^2*a := mul_pos (sq_pos_of_pos hN') ha
  have h : (N : ℝ)^2*a ≤ ‖1+(((N : ℝ)^2 : ℝ) : ℂ)*z‖ := calc
    _ ≤ (N : ℝ)^2*z.re := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    _ ≤ (1+(((N : ℝ)^2 : ℝ) : ℂ)*z).re := by rw [primitiveMatchedFactor_re]; linarith
    _ ≤ ‖1+(((N : ℝ)^2 : ℝ) : ℂ)*z‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rw [norm_inv]
  exact inv_anti₀ hFloor h

theorem primitiveMatchedCorrection_analyticOnNhd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (N : ℕ) (f : X → ℂ) (U : Set X) (hf : AnalyticOnNhd ℂ f U)
    (hRe : ∀ x ∈ U, 0 ≤ (f x).re) :
    AnalyticOnNhd ℂ (fun x => (1+(((N : ℝ)^2 : ℝ) : ℂ)*f x)⁻¹) U := by
  intro x hx
  exact (analyticAt_const.add (analyticAt_const.mul (hf x hx))).inv
    (primitiveMatchedFactor_ne_zero N (f x) (hRe x hx))

end PeriodicAcoustic.Class70
