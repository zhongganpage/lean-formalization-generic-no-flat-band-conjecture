import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The real Cauchy system on an absolutely continuous directional orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace PeriodicAcoustic.Remark053

structure RealCauchyPair (a b y z : ℝ → ℝ) : Prop where
  valueAC : ∀ l r, AbsolutelyContinuousOnInterval y l r
  fluxAC : ∀ l r, AbsolutelyContinuousOnInterval z l r
  equations : ∀ᵐ t : ℝ, HasDerivAt y (a t * z t) t ∧ HasDerivAt z (b t * y t) t

private theorem ac_endpoint_le {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b) (hd : ∀ᵐ t : ℝ, 0 ≤ deriv F t) :
    F a ≤ F b := by
  have h := intervalIntegral.integral_nonneg_of_ae hab hd
  rw [hF.integral_deriv_eq_sub] at h
  exact sub_nonneg.mp h

private theorem acEnergy_zero_of_zero {F F' : ℝ → ℝ} {C x₀ : ℝ}
    (hNonneg : ∀ t, 0 ≤ F t) (hAC : ∀ l r, AbsolutelyContinuousOnInterval F l r)
    (hDerivative : ∀ᵐ t : ℝ, HasDerivAt F (F' t) t ∧ |F' t| ≤ C * F t)
    (h0 : F x₀ = 0) (x : ℝ) : F x = 0 := by
  let e (c t : ℝ) := Real.exp (c*t)
  have he (c t : ℝ) : HasDerivAt (e c) (e c t*c) t := by
    simpa only [e,mul_one,id_eq] using ((hasDerivAt_id t).const_mul c).exp
  have heAC (c l r : ℝ) : AbsolutelyContinuousOnInterval (e c) l r :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hinc : ∀ᵐ t : ℝ, 0 ≤ deriv (fun t => e C t*F t) t := by
    filter_upwards [hDerivative] with t ht
    have hd : HasDerivAt (fun t => e C t*F t) (e C t*C*F t+e C t*F' t) t := (he C t).mul ht.1
    rw [hd.deriv]
    have h : 0 ≤ C*F t + F' t := by linarith only [(abs_le.mp ht.2).1]
    rw [mul_assoc,← mul_add]
    exact mul_nonneg (Real.exp_pos _).le h
  have hdec : ∀ᵐ t : ℝ, 0 ≤ deriv (fun t => -(e (-C) t*F t)) t := by
    filter_upwards [hDerivative] with t ht
    have hd : HasDerivAt (fun t => -(e (-C) t*F t))
        (-(e (-C) t * -C * F t + e (-C) t * F' t)) t := ((he (-C) t).mul ht.1).neg
    rw [hd.deriv]
    have h : 0 ≤ C*F t-F' t := sub_nonneg.mpr (abs_le.mp ht.2).2
    have he' : -(e (-C) t * -C * F t + e (-C) t * F' t) =
        e (-C) t * (C*F t-F' t) := by ring
    rw [he']
    exact mul_nonneg (Real.exp_pos _).le h
  apply le_antisymm _ (hNonneg x)
  rcases le_total x x₀ with hx | hx
  · have h := ac_endpoint_le hx ((heAC C x x₀).fun_mul (hAC x x₀)) hinc
    rw [h0,mul_zero] at h
    exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  · have h := ac_endpoint_le hx (((heAC (-C) x₀ x).fun_mul (hAC x₀ x)).neg) hdec
    change -(e (-C) x₀*F x₀) ≤ -(e (-C) x*F x) at h
    rw [h0,mul_zero,neg_zero] at h
    exact nonpos_of_mul_nonpos_right (neg_nonneg.mp h) (Real.exp_pos _)

theorem realCauchy_zero_of_zero_initial {a b y z : ℝ → ℝ} (h : RealCauchyPair a b y z)
    {C : ℝ} (hC : ∀ᵐ t : ℝ, |a t+b t| ≤ C) {x₀ : ℝ}
    (hy₀ : y x₀ = 0) (hz₀ : z x₀ = 0) (x : ℝ) : y x = 0 ∧ z x = 0 := by
  let E (t : ℝ) := y t^2+z t^2
  have hAC (l r : ℝ) : AbsolutelyContinuousOnInterval E l r := by
    have he : E = (fun t => y t*y t) + (fun t => z t*z t) := by
      funext t
      simp only [E,pow_two,Pi.add_apply]
    rw [he]
    exact ((h.valueAC l r).fun_mul (h.valueAC l r)).add ((h.fluxAC l r).fun_mul (h.fluxAC l r))
  have hD : ∀ᵐ t : ℝ, HasDerivAt E (2*(a t+b t)*y t*z t) t ∧
      |2*(a t+b t)*y t*z t| ≤ C*E t := by
    filter_upwards [h.equations,hC] with t ht hc
    constructor
    · have hd := (ht.1.pow 2).add (ht.2.pow 2)
      have he : (2 : ℕ) * y t^(2-1 : ℕ) * (a t*z t) +
          (2 : ℕ) * z t^(2-1 : ℕ) * (b t*y t) = 2*(a t+b t)*y t*z t := by
        norm_num
        ring
      exact he ▸ hd
    · have hb : |2*y t*z t| ≤ E t := by
        apply abs_le.mpr
        change -(y t^2+z t^2) ≤ 2*y t*z t ∧ 2*y t*z t ≤ y t^2+z t^2
        constructor <;> nlinarith only [sq_nonneg (y t+z t),sq_nonneg (y t-z t)]
      rw [show 2*(a t+b t)*y t*z t = (a t+b t)*(2*y t*z t) by ring,abs_mul]
      exact mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc)
  have hz : E x = 0 := acEnergy_zero_of_zero (x₀ := x₀) (fun _ => by dsimp [E]; positivity) hAC hD
    (by simp [E,hy₀,hz₀]) x
  have he : y x^2 = 0 ∧ z x^2 = 0 :=
    (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hz
  exact ⟨by nlinarith only [he.1],by nlinarith only [he.2]⟩

theorem RealCauchyPair.linearCombination {a b y z v w : ℝ → ℝ}
    (h : RealCauchyPair a b y z) (h' : RealCauchyPair a b v w) (c d : ℝ) :
    RealCauchyPair a b (fun t => c*y t+d*v t) (fun t => c*z t+d*w t) := by
  refine ⟨fun l r => ((h.valueAC l r).const_mul c).add ((h'.valueAC l r).const_mul d),
    fun l r => ((h.fluxAC l r).const_mul c).add ((h'.fluxAC l r).const_mul d),?_⟩
  filter_upwards [h.equations,h'.equations] with t ht ht'
  constructor
  · have he : c*(a t*z t)+d*(a t*w t) = a t*(c*z t+d*w t) := by ring
    exact he ▸ (ht.1.const_mul c).add (ht'.1.const_mul d)
  · have he : c*(b t*y t)+d*(b t*v t) = b t*(c*y t+d*v t) := by ring
    exact he ▸ (ht.2.const_mul c).add (ht'.2.const_mul d)

theorem realCauchy_wronskian_eq {a b y z v w : ℝ → ℝ} (h : RealCauchyPair a b y z)
    (h' : RealCauchyPair a b v w) (s t : ℝ) :
    y t*w t-v t*z t = y s*w s-v s*z s := by
  let W (r : ℝ) := y r*w r-v r*z r
  have hAC : AbsolutelyContinuousOnInterval W s t :=
    ((h.valueAC s t).fun_mul (h'.fluxAC s t)).sub ((h'.valueAC s t).fun_mul (h.fluxAC s t))
  have hD : ∀ᵐ r : ℝ, r ∈ uIcc s t → HasDerivAt W 0 r := by
    filter_upwards [h.equations,h'.equations] with r hr hr' _
    have hW := (hr.1.mul hr'.2).sub (hr'.1.mul hr.2)
    have he : a r*z r*w r+y r*(b r*v r) - (a r*w r*z r+v r*(b r*y r)) = 0 := by ring
    exact he ▸ hW
  obtain ⟨c,hc⟩ := hAC.const_of_ae_hasDerivAt_zero hD
  exact (hc t right_mem_uIcc).trans (hc s left_mem_uIcc).symm


end PeriodicAcoustic.Remark053
