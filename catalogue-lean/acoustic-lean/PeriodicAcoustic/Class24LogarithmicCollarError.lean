import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A logarithmically shrinking collar still gives superpolynomially
small terminal errors at each fixed stretch. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class24

private theorem eventually_log_one_add_pow_le_sqrt (p : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1+Real.log x)^p ≤ (2 : ℝ)^p*Real.sqrt x := by
  let r : ℝ := 1/(2*((p : ℝ)+1))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrp : r*(p : ℝ) ≤ 1/2 := by
    dsimp only [r]
    have hp : 0 < 2*((p : ℝ)+1) := by positivity
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hp).mpr (by ring_nf; linarith)
  have hlog := (isLittleO_log_rpow_atTop hr).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hlog,eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  have hxr : 0 ≤ x^r := Real.rpow_nonneg hx₀ _
  have hLog : Real.log x ≤ x^r := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx₁),abs_of_nonneg hxr,one_mul] using hx
  have h1 : (1 : ℝ) ≤ x^r := Real.one_le_rpow hx₁ hr.le
  have hbase : 0 ≤ 1+Real.log x := by have h := Real.log_nonneg hx₁; positivity
  calc
    _ ≤ (2*x^r)^p := pow_le_pow_left₀ hbase (by linarith only [hLog,h1]) _
    _ = (2 : ℝ)^p*x^(r*(p : ℝ)) := by
      rw [mul_pow,Real.rpow_mul hx₀,Real.rpow_natCast]
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ hrp) (by positivity)

theorem tendsto_pow_mul_exp_neg_div_log_pow
    (a : ℝ) (ha : 0 < a) (m p : ℕ) :
    Tendsto (fun x : ℝ => x^m*Real.exp (-a*x/(1+Real.log x)^p)) atTop (𝓝 0) := by
  let c := a/(2 : ℝ)^p
  have hc : 0 < c := by dsimp only [c]; positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*m : ℕ) : ℝ) c hc).comp
    Real.tendsto_sqrt_atTop
  have ht' : Tendsto (fun x : ℝ => x^m*Real.exp (-c*Real.sqrt x)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply,Real.rpow_natCast,pow_mul,Real.sq_sqrt hx]
  have hNonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ x^m*Real.exp (-a*x/(1+Real.log x)^p) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (pow_nonneg hx _) (Real.exp_nonneg _)
  refine squeeze_zero' hNonneg ?_ ht'
  filter_upwards [eventually_log_one_add_pow_le_sqrt p,eventually_ge_atTop (1 : ℝ)] with x hLog hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx₀
  have hlogPos : 0 < (1+Real.log x)^p := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hx)) _
  have hCompare : c*Real.sqrt x ≤ a*x/(1+Real.log x)^p := by
    calc
      _ = a*x/((2 : ℝ)^p*Real.sqrt x) := by
        dsimp only [c]
        have hsq := Real.sq_sqrt hx₀.le
        field_simp [hs.ne']
        nlinarith only [hsq]
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg ha.le hx₀.le) hlogPos hLog
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hx₀.le _)
  rw [neg_mul,neg_div]
  simpa only [neg_mul] using neg_le_neg hCompare

theorem tendsto_logarithmic_collar_error_div_pow
    (a : ℝ) (ha : 0 < a) (m p : ℕ) :
    Tendsto (fun h => Real.exp (-a/(h*(1-Real.log h)^p))/h^m)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := (tendsto_pow_mul_exp_neg_div_log_pow a ha m p).comp tendsto_inv_nhdsGT_zero
  refine ht.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with h hh
  simp only [Function.comp_apply,Real.log_inv,sub_eq_add_neg,inv_pow]
  have he : -a*h⁻¹/(1+-Real.log h)^p = -a/(h*(1+-Real.log h)^p) := by
    rw [show -a*h⁻¹ = -a/h by rw [div_eq_mul_inv],div_div]
  rw [he]
  exact mul_comm _ _

end PeriodicAcoustic.Class24
