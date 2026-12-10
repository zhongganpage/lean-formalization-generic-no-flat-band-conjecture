import PeriodicAcoustic.Class20PeriodicFirstOrder
import PeriodicAcoustic.Class20AxialRiccatiFactorization

/-! An exact periodic inverse symbol for the left axial factor and its
order-minus-one bound, uniform in the semiclassical parameter. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

/-- The positive-real-part coefficient excludes periodic solutions of
the homogeneous first-order equation. -/
theorem periodicFirstOrder_homogeneous_unique {a w : ℝ → ℂ}
    (ha : Continuous a) (hwP : Function.Periodic w 1) {c : ℝ}
    (hc : 0 < c) (hRe : ∀ t, c ≤ (a t).re)
    (hw : ∀ t, HasDerivAt w (a t*w t) t) : w = 0 := by
  let A (s : ℝ) := ∫ t in 0..s, a t
  let g (s : ℝ) := Complex.exp (-A s)*w s
  have hA (s : ℝ) : HasDerivAt A (a s) s :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have he : HasDerivAt (fun t => Complex.exp (-A t)) (Complex.exp (-A s)*(-a s)) s :=
      (Complex.hasDerivAt_exp (-A s)).comp s (hA s).neg
    have hProduct := he.mul (hw s)
    rw [show Complex.exp (-A s)*(-a s)*w s+Complex.exp (-A s)*(a s*w s) = 0 by ring]
      at hProduct
    exact hProduct
  have hconst (s : ℝ) : g s = g 0 := by
    apply sub_eq_zero.mp
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℂ))
      (fun t _ => hg t) (intervalIntegrable_const (μ := volume))]
    simp
  have hw0 : w 0 = 0 := by
    have he := hconst 1
    have hw1 : w 1 = w 0 := by simpa only [zero_add] using hwP 0
    dsimp only [g,A] at he
    rw [hw1,intervalIntegral.integral_same,neg_zero,Complex.exp_zero,one_mul] at he
    have hProd : (1-Complex.exp (-(∫ t in (0 : ℝ)..1, a t)))*w 0 = 0 := by
      rw [sub_mul,one_mul,he,sub_self]
    exact (mul_eq_zero.mp hProd).resolve_left
      (one_sub_exp_neg_integral_ne_zero ha hc hRe)
  funext t
  have he := hconst t
  dsimp only [g] at he
  rw [hw0,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.exp_ne_zero _)

/-- Conjugation by an axial momentum mode changes the coefficient of
the scalar one-period inverse. -/
def axialLeftSymbol (h : ℝ) (a : ℝ → ℂ) (η : ℂ) : ℝ → ℂ :=
  periodicFirstOrderInverse (fun t => (a t-Complex.I*η)/(h : ℂ))
    (fun _ => Complex.I/(h : ℂ))

theorem periodic_axialLeftSymbol (h : ℝ) {a : ℝ → ℂ} (ha : Continuous a)
    (haP : Function.Periodic a 1) (η : ℂ) :
    Function.Periodic (axialLeftSymbol h a η) 1 :=
  periodic_periodicFirstOrderInverse ((ha.sub continuous_const).div_const _)
    (fun t => by rw [haP t]) (fun _ => rfl)

/-- The periodic symbol inverts the left factor on an axial mode. -/
theorem axialLeftSymbol_equation {h c : ℝ} (hh : 0 < h) (hc : 0 < c)
    {a : ℝ → ℂ} (ha : Continuous a) (haP : Function.Periodic a 1)
    (η : ℂ) (hRe : ∀ t, c ≤ (a t-Complex.I*η).re) (t : ℝ) :
    axialFirstOrder h (fun s => η+Complex.I*a s) (axialLeftSymbol h a η) t = 1 := by
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  let b (s : ℝ) := (a s-Complex.I*η)/(h : ℂ)
  have hb : Continuous b := (ha.sub continuous_const).div_const _
  have hbP : Function.Periodic b 1 := fun s => by dsimp only [b]; rw [haP s]
  have hbRe (s : ℝ) : c/h ≤ (b s).re := by
    dsimp only [b]
    rw [Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right (hRe s) hh.le
  have hw : HasDerivAt (axialLeftSymbol h a η)
      (b t*axialLeftSymbol h a η t+Complex.I/(h : ℂ)) t :=
    hasDerivAt_periodicFirstOrderInverse hb continuous_const hbP (fun _ => rfl)
      (c/h) (div_pos hc hh) hbRe t
  unfold axialFirstOrder
  rw [hw.deriv]
  dsimp only [b]
  field_simp [hh']
  linear_combination (η*axialLeftSymbol h a η t-1)*Complex.I_sq

/-- Uniform order-minus-one estimate. The bound holds for complex
axial momentum as long as the shifted coefficient keeps its positive
real-part margin. -/
theorem norm_axialLeftSymbol_le {h c : ℝ} (hh : 0 < h) (hc : 0 < c)
    {a : ℝ → ℂ} (ha : Continuous a) (haP : Function.Periodic a 1)
    (B : ℝ) (hB : 0 ≤ B) (haB : ∀ t, ‖a t‖ ≤ B)
    (η : ℂ) (hRe : ∀ t, c ≤ (a t-Complex.I*η).re) (t : ℝ) :
    ‖axialLeftSymbol h a η t‖ ≤ (2*(1/c+(1+B/c)))/(1+|η.re|) := by
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  let b (s : ℝ) := (a s-Complex.I*η)/(h : ℂ)
  let w := axialLeftSymbol h a η
  have hb : Continuous b := (ha.sub continuous_const).div_const _
  have hbP : Function.Periodic b 1 := fun s => by dsimp only [b]; rw [haP s]
  have hbRe (s : ℝ) : c/h ≤ (b s).re := by
    dsimp only [b]
    rw [Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right (hRe s) hh.le
  have hc' : 0 < c/h := div_pos hc hh
  have hwD (s : ℝ) : HasDerivAt w (b s*w s+Complex.I/(h : ℂ)) s :=
    hasDerivAt_periodicFirstOrderInverse hb continuous_const hbP (fun _ => rfl)
      (c/h) hc' hbRe s
  have hwB : ‖w t‖ ≤ 1/c := by
    change ‖periodicFirstOrderInverse b (fun _ => Complex.I/(h : ℂ)) t‖ ≤ _
    have he := norm_periodicFirstOrderInverse_le (f := fun _ => Complex.I/(h : ℂ)) hb (c/h) (1/h) hc'
      (div_nonneg zero_le_one hh.le) hbRe
      (fun s => by simp [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]) t
    convert he using 1
    field_simp [hh.ne',hc.ne']
  have hwLarge (hη : η ≠ 0) : ‖w t‖ ≤ (1+B/c)/‖η‖ := by
    have hηN : 0 < ‖η‖ := norm_pos_iff.mpr hη
    let f (s : ℝ) := a s / ((h : ℂ)*η)
    let v := periodicFirstOrderInverse b f
    have hf : Continuous f := ha.div_const _
    have hfP : Function.Periodic f 1 := fun s => by dsimp only [f]; rw [haP s]
    have hvD (s : ℝ) : HasDerivAt v (b s*v s+f s) s :=
      hasDerivAt_periodicFirstOrderInverse hb hf hbP hfP (c/h) hc' hbRe s
    have hDiff (s : ℝ) : HasDerivAt (fun x => w x-η⁻¹-v x)
        (b s*(w s-η⁻¹-v s)) s := by
      have he := ((hwD s).sub_const η⁻¹).sub (hvD s)
      rw [show b s*w s+Complex.I/(h : ℂ)-(b s*v s+f s) =
          b s*(w s-η⁻¹-v s) by
        dsimp only [b,f]
        field_simp [hh',hη]
        ring] at he
      exact he
    have hDiffP : Function.Periodic (fun x => w x-η⁻¹-v x) 1 := fun s => by
      change w (s+1)-η⁻¹-v (s+1) = w s-η⁻¹-v s
      have hwP : Function.Periodic w 1 := periodic_axialLeftSymbol h ha haP η
      have hvP : Function.Periodic v 1 := periodic_periodicFirstOrderInverse hb hbP hfP
      rw [hwP s, hvP s]
    have hz := congrFun (periodicFirstOrder_homogeneous_unique hb hDiffP hc' hbRe hDiff) t
    have hwEq : w t = η⁻¹+v t := by
      change w t-η⁻¹-v t = 0 at hz
      linear_combination hz
    have hvB : ‖v t‖ ≤ B/(h*‖η‖)/(c/h) :=
      norm_periodicFirstOrderInverse_le hb (c/h) (B/(h*‖η‖)) hc'
        (div_nonneg hB (mul_nonneg hh.le hηN.le)) hbRe
        (fun s => by
          dsimp only [f]
          rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
          exact div_le_div_of_nonneg_right (haB s) (mul_nonneg hh.le hηN.le)) t
    calc
      ‖w t‖ ≤ ‖η⁻¹‖+‖v t‖ := by rw [hwEq]; exact norm_add_le _ _
      _ ≤ ‖η‖⁻¹+B/(h*‖η‖)/(c/h) := by rw [norm_inv]; exact add_le_add_right hvB _
      _ = (1+B/c)/‖η‖ := by field_simp [hh.ne',hc.ne',hηN.ne']
  have hC₁ : 0 ≤ 1/c := div_nonneg zero_le_one hc.le
  have hC₂ : 0 ≤ 1+B/c := add_nonneg zero_le_one (div_nonneg hB hc.le)
  have hηRe := Complex.abs_re_le_norm η
  have hηRe0 : 0 ≤ |η.re| := abs_nonneg _
  rw [le_div_iff₀ (by positivity)]
  by_cases hSmall : |η.re| ≤ 1
  · calc
      ‖w t‖*(1+|η.re|) ≤ (1/c)*2 :=
        mul_le_mul hwB (by linarith) (by positivity) hC₁
      _ ≤ _ := by linarith
  · have hηN : 0 < ‖η‖ := by linarith
    have hS : 1+|η.re| ≤ 2*‖η‖ := by linarith
    calc
      ‖w t‖*(1+|η.re|) ≤ ((1+B/c)/‖η‖)*(2*‖η‖) :=
        mul_le_mul (hwLarge (norm_pos_iff.mp hηN)) hS (by positivity)
          (div_nonneg hC₂ hηN.le)
      _ = 2*(1+B/c) := by field_simp [hηN.ne']
      _ ≤ _ := by linarith

end PeriodicAcoustic.Class20
