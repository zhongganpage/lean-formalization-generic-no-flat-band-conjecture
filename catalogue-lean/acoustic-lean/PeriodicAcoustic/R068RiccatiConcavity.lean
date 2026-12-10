import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! Finite-speed scalar Floquet rigidity from the positive periodic Riccati inverse. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace PeriodicAcoustic.Remark068

/-- The weighted one-period formula for the real periodic equation
' a w − σ w′ = f '. The chosen weight is normalized at the evaluation point. -/
theorem periodic_damped_formula {σ : ℝ} {a f w : ℝ → ℝ}
    (ha : Continuous a) (hf : Continuous f) (hw : Function.Periodic w 1)
    (hd : ∀ t, HasDerivAt w ((a t * w t - f t) / σ) t) (x : ℝ) :
    (1 - Real.exp (-(∫ t in x..x+1, a t / σ))) * w x =
      ∫ t in x..x+1, Real.exp (-(∫ u in x..t, a u / σ)) * f t / σ := by
  let A (t : ℝ) := ∫ u in x..t, a u / σ
  let m (t : ℝ) := Real.exp (-A t)
  let g (t : ℝ) := m t * f t / σ
  have ha' : Continuous (fun t => a t / σ) := ha.div_const _
  have hA (t : ℝ) : HasDerivAt A (a t / σ) t :=
    intervalIntegral.integral_hasDerivAt_right (ha'.intervalIntegrable x t)
      ha'.aestronglyMeasurable.stronglyMeasurableAtFilter ha'.continuousAt
  have hm (t : ℝ) : HasDerivAt m (m t * -(a t / σ)) t := (hA t).neg.exp
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun t => (hm t).continuousAt
  have hgc : Continuous g := (hmc.mul hf).div_const _
  have hp (t : ℝ) : HasDerivAt (fun t => m t * w t) (-g t) t := by
    have hp := (hm t).mul (hd t)
    have he : (m t * -(a t / σ)) * w t + m t * ((a t*w t-f t)/σ) = -g t := by
      dsimp only [g]
      ring
    rw [he] at hp
    exact hp
  have hm₀ : m x = 1 := by simp [m,A]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := x+1)
    (fun t _ => hp t) (hgc.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, hw x, hm₀, one_mul] at hFTC
  change (1 - m (x+1)) * w x = ∫ t in x..x+1, g t
  linarith only [hFTC]

private theorem periodic_damped_denominator_pos {σ : ℝ} (hσ : 0 < σ) {a : ℝ → ℝ}
    (ha : Continuous a) (haPos : ∀ t, 0 < a t) (x : ℝ) :
    0 < 1 - Real.exp (-(∫ t in x..x+1, a t / σ)) := by
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  apply neg_lt_zero.mpr
  exact intervalIntegral.intervalIntegral_pos_of_pos ((ha.div_const σ).intervalIntegrable _ _)
    (fun t => div_pos (haPos t) hσ) (by linarith)

theorem periodic_dampedSolution_nonneg {σ : ℝ} (hσ : 0 < σ) {a f w : ℝ → ℝ}
    (ha : Continuous a) (haPos : ∀ t, 0 < a t) (hf : Continuous f)
    (hfNonneg : ∀ t, 0 ≤ f t) (hw : Function.Periodic w 1)
    (hd : ∀ t, HasDerivAt w ((a t * w t - f t) / σ) t) (x : ℝ) : 0 ≤ w x := by
  have hD := periodic_damped_denominator_pos hσ ha haPos x
  apply nonneg_of_mul_nonneg_right _ hD
  rw [periodic_damped_formula ha hf hw hd x]
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ =>
    div_nonneg (mul_nonneg (Real.exp_pos _).le (hfNonneg t)) hσ.le

theorem periodic_dampedSolution_pos {σ : ℝ} (hσ : 0 < σ) {a f w : ℝ → ℝ}
    (ha : Continuous a) (haPos : ∀ t, 0 < a t) (hf : Continuous f)
    (hfPeriodic : Function.Periodic f 1) (hfNonneg : ∀ t, 0 ≤ f t) (hfPos : ∃ t, 0 < f t)
    (hw : Function.Periodic w 1) (hd : ∀ t, HasDerivAt w ((a t * w t - f t) / σ) t)
    (x : ℝ) : 0 < w x := by
  have hD := periodic_damped_denominator_pos hσ ha haPos x
  apply pos_of_mul_pos_right _ hD.le
  rw [periodic_damped_formula ha hf hw hd x]
  have hA : Continuous (fun t => ∫ u in x..t, a u / σ) := by
    have ha' := ha.div_const σ
    exact continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (ha'.intervalIntegrable x t)
        ha'.aestronglyMeasurable.stronglyMeasurableAtFilter ha'.continuousAt).continuousAt
  have hI : Continuous (fun t => Real.exp (-(∫ u in x..t, a u / σ)) * f t / σ) :=
    ((Real.continuous_exp.comp hA.neg).mul hf).div_const _
  obtain ⟨y,hy⟩ := hfPos
  obtain ⟨z,hz,heq⟩ := hfPeriodic.exists_mem_Ico zero_lt_one y x
  refine intervalIntegral.integral_pos (by linarith) hI.continuousOn (fun t _ => ?_) ⟨z,⟨hz.1,hz.2.le⟩,?_⟩
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hfNonneg t)) hσ.le
  · rw [← heq]
    exact div_pos (mul_pos (Real.exp_pos _) hy) hσ

/-- A positive real Riccati representative for the sign convention
of the expanding exponent used in this comparison. -/
structure PositivePeriodicRiccati (σ : ℝ) (V r : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < r t
  periodic : Function.Periodic r 1
  hasDeriv : ∀ t, HasDerivAt r ((r t^2 - V t) / σ) t

private theorem PositivePeriodicRiccati.continuous {σ : ℝ} {V r : ℝ → ℝ}
    (hr : PositivePeriodicRiccati σ V r) : Continuous r :=
  continuous_iff_continuousAt.mpr fun t => (hr.hasDeriv t).continuousAt

theorem positivePeriodicRiccati_unique {σ : ℝ} (hσ : 0 < σ) {V r q : ℝ → ℝ}
    (hr : PositivePeriodicRiccati σ V r) (hq : PositivePeriodicRiccati σ V q) : r = q := by
  funext x
  have hp : Function.Periodic (fun t => r t - q t) 1 := fun t => by
    simp only [hr.periodic t,hq.periodic t]
  have hd (t : ℝ) : HasDerivAt (fun t => r t - q t)
      (((r t + q t) * (r t - q t) - (0 : ℝ → ℝ) t) / σ) t := by
    have hp := (hr.hasDeriv t).sub (hq.hasDeriv t)
    have he : (r t^2-V t)/σ-(q t^2-V t)/σ =
        ((r t+q t)*(r t-q t)-(0 : ℝ → ℝ) t)/σ := by
      simp only [Pi.zero_apply,sub_zero]
      ring
    rw [he] at hp
    exact hp
  have h := periodic_damped_formula (hr.continuous.add hq.continuous) continuous_zero hp hd x
  simp only [Pi.zero_apply, mul_zero, zero_div, intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (periodic_damped_denominator_pos hσ (hr.continuous.add hq.continuous)
      (fun t => add_pos (hr.pos t) (hq.pos t)) x).ne')

/-- The positive Riccati representative is strictly above the affine
combination of the endpoint representatives for differing waveforms. -/
theorem riccati_above_affine {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = 1) {V W r q p : ℝ → ℝ} (hVW : V ≠ W)
    (hr : PositivePeriodicRiccati σ V r) (hq : PositivePeriodicRiccati σ W q)
    (hp : PositivePeriodicRiccati σ (fun t => a*V t + b*W t) p) (x : ℝ) :
    a*r x + b*q x < p x := by
  let s (t : ℝ) := a*r t + b*q t
  let d (t : ℝ) := p t - s t
  let f (t : ℝ) := a*b*(r t-q t)^2
  have hs : Continuous s := (hr.continuous.const_mul a).add (hq.continuous.const_mul b)
  have hf : Continuous f := ((hr.continuous.sub hq.continuous).pow 2).const_mul (a*b)
  have hFp : Function.Periodic f 1 := fun t => by simp only [f,hr.periodic t,hq.periodic t]
  have hDp : Function.Periodic d 1 := fun t => by simp only [d,s,hp.periodic t,hr.periodic t,hq.periodic t]
  have hfPos : ∃ t, 0 < f t := by
    by_contra h
    push Not at h
    apply hVW
    funext t
    have heAll : r = q := funext fun t => by
      by_contra hn
      exact ((h t).not_gt (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))))
    have hder := (hr.hasDeriv t).deriv.symm.trans (congrArg (fun g => deriv g t) heAll)
    rw [(hq.hasDeriv t).deriv, congrFun heAll t] at hder
    have h' := (div_left_inj' hσ.ne').mp hder
    linarith only [h']
  have hD (t : ℝ) : HasDerivAt d (((p t+s t)*d t-f t)/σ) t := by
    have hw := (hp.hasDeriv t).sub (((hr.hasDeriv t).const_mul a).add
      ((hq.hasDeriv t).const_mul b))
    have he : (p t^2-(a*V t+b*W t))/σ -
        (a*((r t^2-V t)/σ) + b*((q t^2-W t)/σ)) = ((p t+s t)*d t-f t)/σ := by
      dsimp only [d,s,f]
      field_simp [hσ.ne']
      have ha' : a = 1-b := by linarith only [hab]
      rw [ha']
      ring
    rw [he] at hw
    exact hw
  exact sub_pos.mp (periodic_dampedSolution_pos hσ (hp.continuous.add hs)
    (fun t => add_pos (hp.pos t) (add_pos (mul_pos ha (hr.pos t)) (mul_pos hb (hq.pos t))))
    hf hFp (fun _ => mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)) hfPos hDp hD x)

def riccatiExponent (r : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, r t

theorem strictConcaveOn_riccatiExponent {σ : ℝ} (hσ : 0 < σ) {I : Set ℝ} (hI : Convex ℝ I)
    (V f : ℝ → ℝ) (hf : f ≠ 0) (r : ℝ → ℝ → ℝ)
    (hr : ∀ z ∈ I, PositivePeriodicRiccati σ (fun t => V t + z*f t) (r z)) :
    StrictConcaveOn ℝ I (fun z => riccatiExponent (r z)) := by
  refine ⟨hI,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let z := a*x + b*y
  have hz : z ∈ I := hI hx hy ha.le hb.le hab
  have hp : PositivePeriodicRiccati σ (fun t => a*(V t+x*f t) + b*(V t+y*f t)) (r z) := by
    have he : (fun t => V t + z*f t) = fun t => a*(V t+x*f t) + b*(V t+y*f t) := by
      funext t
      dsimp only [z]
      have ha' : a = 1-b := by linarith only [hab]
      rw [ha']
      ring
    rw [← he]
    exact hr z hz
  have hne : (fun t => V t+x*f t) ≠ (fun t => V t+y*f t) := by
    intro he
    apply hf
    funext t
    have h := congrFun he t
    have h' : (x-y)*f t = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hxy)
  have hP (t : ℝ) : a*r x t + b*r y t < r z t :=
    riccati_above_affine hσ ha hb hab hne (hr x hx) (hr y hy) hp t
  have hxC := (hr x hx).continuous.const_mul a
  have hyC := (hr y hy).continuous.const_mul b
  have hzC := (hr z hz).continuous
  have h := intervalIntegral.intervalIntegral_pos_of_pos
    ((hzC.sub (hxC.add hyC)).intervalIntegrable 0 1) (fun t => sub_pos.mpr (hP t)) zero_lt_one
  change 0 < ∫ t in (0:ℝ)..1, r z t - (a*r x t + b*r y t) at h
  have hsub := intervalIntegral.integral_sub (μ := volume) (f := r z)
    (g := fun t => a*r x t+b*r y t) (hzC.intervalIntegrable 0 1)
    ((hxC.add hyC).intervalIntegrable 0 1)
  have hadd := intervalIntegral.integral_add (μ := volume) (f := fun t => a*r x t)
    (g := fun t => b*r y t) (hxC.intervalIntegrable 0 1) (hyC.intervalIntegrable 0 1)
  rw [hsub,hadd,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  exact sub_pos.mp h


end PeriodicAcoustic.Remark068
