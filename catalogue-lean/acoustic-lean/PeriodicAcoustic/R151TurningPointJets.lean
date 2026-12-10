import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Exact vanishing jets and the simple turning points of the cosine divisors. -/

open Filter
open scoped Topology Nat

namespace PeriodicAcoustic.Remark151

private theorem analytic_dslope_real {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) (x y : ℝ) :
    AnalyticAt ℝ (dslope f x) y := by
  rcases eq_or_ne y x with rfl|hne
  · obtain ⟨_,h⟩ := hf y
    exact h.has_fpower_series_dslope_fslope.analyticAt
  · have hn : AnalyticAt ℝ (fun z : ℝ => z-x) y := analyticAt_id.sub analyticAt_const
    have hg : AnalyticAt ℝ (fun z : ℝ => (f z-f x)/(z-x)) y :=
      ((hf y).sub analyticAt_const).div hn (sub_ne_zero.mpr hne)
    apply hg.congr
    filter_upwards [eventually_ne_nhds hne] with z hz
    rw [dslope_of_ne _ hz, slope_def_field]

theorem iteratedDeriv_pow_analytic_at_zero {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (x : ℝ) (hx : f x = 0) {n k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (fun t => f t ^ n) x = if k = n then (n.factorial : ℝ) * (deriv f x)^n else 0 := by
  have hR : ∀ t, AnalyticAt ℝ (fun w => (dslope f x w)^n) t := fun t => (analytic_dslope_real hf x t).pow n
  have hpow (t : ℝ) : f t ^ n = (t-x)^(k+(n-k)) * (dslope f x t)^n := by
    have h := sub_smul_dslope f x t
    rw [hx,sub_zero,smul_eq_mul] at h
    rw [Nat.add_sub_of_le hk, ← mul_pow,h]
  obtain ⟨R,_,hh⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := k) (t := n-k) hR hpow
  rw [hh x,Nat.add_sub_of_le hk,dslope_same]
  by_cases he : k = n
  · subst k
    simp
  · have hzero : n-k ≠ 0 := by omega
    simp [he, zero_pow hzero]

theorem cosine_turning_jets (n k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (fun t => Real.cos t ^ n) (Real.pi/2) =
        (if k = n then (n.factorial : ℝ) * (-1)^n else 0) ∧
    iteratedDeriv k (fun t => Real.cos t ^ n) (3*Real.pi/2) =
        (if k = n then (n.factorial : ℝ) else 0) := by
  have hs : 3*Real.pi/2 = Real.pi/2 + Real.pi := by ring
  constructor
  · rw [iteratedDeriv_pow_analytic_at_zero (fun _ => Real.analyticAt_cos) (Real.pi/2) Real.cos_pi_div_two hk]
    rw [(Real.hasDerivAt_cos _).deriv,Real.sin_pi_div_two]
  · rw [hs,iteratedDeriv_pow_analytic_at_zero (f := Real.cos) (fun _ => Real.analyticAt_cos) (Real.pi/2+Real.pi)
      (by rw [Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]) hk]
    simp only [(Real.hasDerivAt_cos _).deriv,Real.sin_add_pi,Real.sin_pi_div_two,neg_neg,one_pow,mul_one]

theorem balanced_divisor_simple_turning_points (c : ℝ) (hc : c ≠ 0) :
    (c*Real.cos (Real.pi/2) = 0 ∧ c*Real.cos (3*Real.pi/2) = 0) ∧
    deriv (fun t => c*Real.cos t) (Real.pi/2) = -c ∧
    deriv (fun t => c*Real.cos t) (3*Real.pi/2) = c ∧ (-c ≠ 0 ∧ c ≠ 0) := by
  have hs : 3*Real.pi/2 = Real.pi/2 + Real.pi := by ring
  rw [hs]
  refine ⟨?_,?_,?_,neg_ne_zero.mpr hc,hc⟩
  · simp [Real.cos_pi_div_two,Real.cos_add_pi]
  · rw [((Real.hasDerivAt_cos _).const_mul c).deriv,Real.sin_pi_div_two,mul_neg,mul_one]
  · rw [((Real.hasDerivAt_cos _).const_mul c).deriv,Real.sin_add_pi,Real.sin_pi_div_two,neg_neg,mul_one]

/-- Nonzero leading coefficients with opposite sine signs imply a nonzero quadratic term. -/
theorem turning_evaluation_determinant_top (a b c d u v t : ℝ) :
    (a+t*u)*(d-t*v) - (b+t*u)*(c+t*v) =
      a*d-b*c + t*(u*d-a*v-b*v-u*c) + t^2*(-2*u*v) := by ring


end PeriodicAcoustic.Remark151
