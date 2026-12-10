import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The weighted angular action determines every moment of its coefficient law. -/

noncomputable section

open Filter MeasureTheory Polynomial
open scoped Topology ENNReal NNReal

namespace PeriodicAcoustic.Remark079

/-- Setting the first momentum to one leaves this function of the square of
the second momentum. It is defined on both sides of zero. -/
def sqrtActionSlice {V : Type*} [MeasurableSpace V] (μ : Measure V) (a : V → ℝ) (t : ℝ) :=
  ∫ v, Real.sqrt (1 + a v * t) ∂μ

/-- The coefficient at order n is the nth weighted moment times the nth
binomial coefficient for the exponent 1/2. -/
def angularActionMomentSeries {V : Type*} [MeasurableSpace V] (μ : Measure V) (a : V → ℝ) :
    FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun n =>
    Ring.choose (1 / 2 : ℝ) n * (∫ v, (a v)^n ∂μ)

theorem half_choose_ne_zero (n : ℕ) : Ring.choose (1 / 2 : ℝ) n ≠ 0 := by
  have hn (k : ℕ) : (1 / 2 : ℝ) ≠ k := by
    intro h
    have h' : (2 : ℕ) * k = 1 := by
      exact_mod_cast (show (2 : ℝ) * (k : ℝ) = 1 by linarith)
    omega
  have hp (k : ℕ) : (descPochhammer ℤ k).smeval (1 / 2 : ℝ) ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast]
      exact mul_ne_zero ih (sub_ne_zero.mpr (by
        simpa only [pow_one, pow_zero, nsmul_eq_mul, mul_one] using hn k))
  rw [Ring.choose_eq_smul, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (by positivity)) (hp n)

private theorem moment_norm_le {V : Type*} [MeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasure μ] (a : V → ℝ) {M : ℝ≥0} (hbound : ∀ v, ‖a v‖ ≤ (M : ℝ))
    (n : ℕ) : ‖∫ v, (a v)^n ∂μ‖ ≤ (M : ℝ)^n * μ.real Set.univ := by
  apply norm_integral_le_of_norm_le_const
  filter_upwards [] with v
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound v) _

/-- The binomial expansion of the action has integrated coefficients.
The uniform coefficient bound supplies a summable majorant for the integral. -/
theorem sqrtActionSlice_hasFPowerSeriesAt {V : Type*} [MeasurableSpace V] (μ : Measure V)
    [IsFiniteMeasure μ] (a : V → ℝ) (ha : Measurable a)
    {M : ℝ≥0} (hM : 0 < M) (hbound : ∀ v, ‖a v‖ ≤ (M : ℝ)) :
    HasFPowerSeriesAt (sqrtActionSlice μ a) (angularActionMomentSeries μ a) 0 := by
  let q : ℝ≥0 := 1/2
  let r : ℝ≥0 := q/M
  let c (n : ℕ) := Ring.choose (1/2 : ℝ) n
  have hMr : (M : ℝ) * (r : ℝ) = (q : ℝ) := by
    change (M : ℝ) * ((q : ℝ)/(M : ℝ)) = q
    rw [← mul_div_assoc, mul_comm (M : ℝ), mul_div_cancel_right₀ _]
    exact_mod_cast hM.ne'
  have hr : 0 < r := div_pos (by norm_num [q]) hM
  have hq : (q : ℝ) < 1 := by norm_num [q]
  have hqRadius : (q : ℝ≥0∞) < (binomialSeries ℝ (1/2 : ℝ)).radius :=
    (show (q : ℝ≥0∞) < 1 by exact_mod_cast hq).trans_le binomialSeries_radius_ge_one
  have hsum : Summable (fun n : ℕ => ‖c n‖ * (q : ℝ)^n) := by
    simpa only [c, binomialSeries, FormalMultilinearSeries.ofScalars_norm] using
      (binomialSeries ℝ (1/2 : ℝ)).summable_norm_mul_pow hqRadius
  have hsumμ := hsum.mul_right (μ.real Set.univ)
  have hrRadius : (r : ℝ≥0∞) ≤ (angularActionMomentSeries μ a).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    refine hsumμ.of_nonneg_of_le (fun _ => by positivity) ?_
    intro n
    simp only [angularActionMomentSeries, FormalMultilinearSeries.ofScalars_norm, norm_mul]
    change ‖c n‖ * ‖∫ v, (a v)^n ∂μ‖ * (r : ℝ)^n ≤
      (‖c n‖ * (q : ℝ)^n) * μ.real Set.univ
    calc
      _ ≤ ‖c n‖ * ((M : ℝ)^n * μ.real Set.univ) * (r : ℝ)^n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (moment_norm_le μ a hbound n) (norm_nonneg _)) (by positivity)
      _ = _ := by rw [← hMr, mul_pow]; ring
  refine HasFPowerSeriesOnBall.hasFPowerSeriesAt (r := (r : ℝ≥0∞)) ⟨hrRadius, ?_, ?_⟩
  · exact_mod_cast hr
  intro t ht
  have ht' : ‖t‖ < (r : ℝ) := by
    simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using ht
  have hv (v : V) : ‖a v*t‖ ≤ (q : ℝ) := by
    rw [norm_mul, ← hMr]
    exact mul_le_mul (hbound v) ht'.le (norm_nonneg _) M.coe_nonneg
  let f (n : ℕ) (v : V) := c n * (a v*t)^n
  have hfNorm (n : ℕ) (v : V) : ‖f n v‖ ≤ ‖c n‖ * (q : ℝ)^n := by
    simp only [f, norm_mul, norm_pow]
    simpa only [norm_mul] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv v) n) (norm_nonneg (c n))
  have hfInt (n : ℕ) : Integrable (f n) μ := by
    refine (integrable_const (‖c n‖ * (q : ℝ)^n)).mono' ?_ (Eventually.of_forall (hfNorm n))
    exact (measurable_const.mul ((ha.mul measurable_const).pow_const n)).aestronglyMeasurable
  have hfSum : Summable (fun n => ∫ v, ‖f n v‖ ∂μ) := by
    refine hsumμ.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    intro n
    calc
      _ ≤ ∫ _ : V, ‖c n‖ * (q : ℝ)^n ∂μ :=
        integral_mono_ae (hfInt n).norm (integrable_const _) (Eventually.of_forall (hfNorm n))
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hpoint (v : V) : HasSum (fun n => f n v) (Real.sqrt (1 + a v*t)) := by
    have hB : a v*t ∈ Metric.eball (0 : ℝ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
      exact (hv v).trans_lt hq
    have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1/2)).hasSum hB
    simpa only [f, c, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, zero_add, Real.sqrt_eq_rpow] using hs
  have hcoeff (n : ℕ) : (∫ v, f n v ∂μ) =
      angularActionMomentSeries μ a n (fun _ => t) := by
    simp only [f, c, angularActionMomentSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, mul_pow, integral_const_mul, integral_mul_const]
    ring
  have hAct : (∫ v, (∑' n, f n v) ∂μ) = sqrtActionSlice μ a t :=
    integral_congr_ae (Eventually.of_forall fun v => (hpoint v).tsum_eq)
  simpa only [hcoeff, hAct, zero_add] using hasSum_integral_of_summable_integral_norm hfInt hfSum

/-- Equality of the angular actions on the line with first momentum one
determines every weighted moment. The positive arguments accumulate at zero. -/
theorem moments_eq_of_angularActions_eq {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    (μ : Measure V) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : V → ℝ) (b : W → ℝ) (ha : Measurable a) (hb : Measurable b)
    {M : ℝ≥0} (hM : 0 < M) (haM : ∀ v, ‖a v‖ ≤ (M : ℝ)) (hbM : ∀ w, ‖b w‖ ≤ (M : ℝ))
    (hEq : ∀ u : ℝ, (∫ v, Real.sqrt (1 + a v*u^2) ∂μ) =
      (∫ w, Real.sqrt (1 + b w*u^2) ∂ν)) :
    ∀ n : ℕ, (∫ v, (a v)^n ∂μ) = (∫ w, (b w)^n ∂ν) := by
  have haS := sqrtActionSlice_hasFPowerSeriesAt μ a ha hM haM
  have hbS := sqrtActionSlice_hasFPowerSeriesAt ν b hb hM hbM
  have hcl : (0 : ℝ) ∈ closure (Set.Ioi 0 \ {0}) := by
    have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
      exact ⟨And.left, fun ht => ⟨ht, ne_of_gt ht⟩⟩
    rw [hset, closure_Ioi]
    exact Set.mem_Ici.mpr (le_refl (0 : ℝ))
  have hnear : ∃ᶠ t in 𝓝[≠] (0 : ℝ), sqrtActionSlice μ a t = sqrtActionSlice ν b t :=
    (mem_closure_ne_iff_frequently_within.mp hcl).mono fun t ht => by
      simpa only [sqrtActionSlice, Real.sq_sqrt (le_of_lt ht)] using hEq (Real.sqrt t)
  have heq := haS.eq_formalMultilinearSeries_of_eventually hbS
    ((haS.analyticAt.frequently_eq_iff_eventually_eq hbS.analyticAt).mp hnear)
  have hcoeff := (FormalMultilinearSeries.ofScalars_series_eq_iff ℝ _ _).mp heq
  intro n
  exact mul_left_cancel₀ (half_choose_ne_zero n) (congrFun hcoeff n)


end PeriodicAcoustic.Remark079
