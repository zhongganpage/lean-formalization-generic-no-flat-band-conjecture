import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! The actual floor cutoff converts a geometric Lie tail and the
similarity amplification into the stage localization exponent. -/

noncomputable section

namespace PeriodicAcoustic.Class20

theorem lie_exponential_tail_below_stage_margin
    (h K C a σ : ℝ) (hh : 0 < h) (hK : 0 < K) (hC : 0 < C)
    (hSmall : σ ≤ a*Real.log 2/(8*C*K)) :
    let N := ⌊a/(C*h*K)⌋₊
    Real.exp (4*σ/h)/(2 : ℝ)^(N+1) ≤
      Real.exp (-(a*Real.log 2/(2*C*h*K))) := by
  intro N
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : a/(C*h*K) ≤ ((N+1 : ℕ) : ℝ) := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (a/(C*h*K))).le
  have hNlog := mul_le_mul_of_nonneg_right hN hLog.le
  have hσ : 4*σ/h ≤ a*Real.log 2/(2*C*h*K) := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by norm_num : (0 : ℝ) ≤ 4)) hh.le
    refine h.trans_eq ?_
    field_simp [hh.ne',hK.ne',hC.ne']
    ring
  have hExp : (2 : ℝ)^(N+1) = Real.exp ((N+1 : ℕ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hExp,← Real.exp_sub,Real.exp_le_exp]
  have hLower : a*Real.log 2/(C*h*K) ≤ (N+1 : ℕ)*Real.log 2 := by
    simpa only [div_mul_eq_mul_div] using hNlog
  have hFactor : a*Real.log 2/(C*h*K) = 2*(a*Real.log 2/(2*C*h*K)) := by
    field_simp [hh.ne',hK.ne',hC.ne']
  rw [hFactor] at hLower
  linarith only [hσ,hLower]

end PeriodicAcoustic.Class20
