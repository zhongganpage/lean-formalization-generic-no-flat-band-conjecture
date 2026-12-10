import PeriodicAcoustic.Class70StripFourierContour
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

/-! Common square-root actions with changing harmonic and metric data. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace PeriodicAcoustic.R089

private theorem periodIntegral_constant (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f 1) (a : ℝ) :
    (∫ s in a..a+1, f s) = ∫ s in (0 : ℝ)..1, f s := by
  let A := fun t : ℝ => ∫ s in (0 : ℝ)..t, f s
  let B (t : ℝ) := A (t+1)-A t
  have hA (t : ℝ) : HasDerivAt A (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hB (t : ℝ) : HasDerivAt B 0 t := by
    have ht : HasDerivAt (fun t : ℝ => t+1) 1 t := (hasDerivAt_id t).add_const 1
    change HasDerivAt ((fun w : ℝ => A (w+1))-A) 0 t
    simpa only [Function.comp_def,one_smul,hp t,sub_self] using
      ((hA (t+1)).scomp t ht).sub (hA t)
  have hconst : B a = B 0 := is_const_of_deriv_eq_zero
    (fun t => (hB t).differentiableAt) (fun t => (hB t).deriv) a 0
  have hsplit : B a = ∫ s in a..a+1, f s := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a (a+1))
    change (∫ s in (0 : ℝ)..a+1, f s)-(∫ s in (0 : ℝ)..a, f s) = _
    rw [← h,add_sub_cancel_left]
  rw [← hsplit,hconst]
  simp [A,B]

private theorem periodicStrip_integral_translate
    (f : ℂ → ℂ) {w : ℝ} (φ : ℂ) (hφ : |φ.im| < w)
    (hf : DifferentiableOn ℂ f {z | |z.im| < w})
    (hp : ∀ z : ℂ, |z.im| < w → f (z+1) = f z) :
    (∫ s in (0 : ℝ)..1, f ((s : ℂ)-φ)) = ∫ s in (0 : ℝ)..1, f (s : ℂ) := by
  let F (t : ℝ) := f ((t : ℂ)+((-φ.im : ℝ) : ℂ)*Complex.I)
  have hArg (t : ℝ) : |((t : ℂ)+((-φ.im : ℝ) : ℂ)*Complex.I).im| < w := by
    simpa [Complex.add_im,Complex.mul_im] using hφ
  have hOpen : IsOpen {z : ℂ | |z.im| < w} := isOpen_lt Complex.continuous_im.abs continuous_const
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let z := fun t : ℝ => (t : ℂ)+((-φ.im : ℝ) : ℂ)*Complex.I
    have h₁ : ContinuousAt z x := by unfold z; fun_prop
    have h₂ : ContinuousAt f (z x) :=
      (hf _ (hArg x)).continuousWithinAt.continuousAt (hOpen.mem_nhds (hArg x))
    exact h₂.comp h₁
  have hP : Function.Periodic F 1 := by
    intro x
    unfold F
    rw [Complex.ofReal_add,Complex.ofReal_one,add_right_comm]
    exact hp _ (hArg x)
  have hs := Class70.periodicStrip_intervalIntegral_eq_shift f w (-φ.im)
    (by rwa [abs_neg]) hf hp
  have hFsub (x : ℝ) : f ((x : ℂ)-φ) = F (x-φ.re) := by
    congr 1
    rw [Complex.ofReal_sub,Complex.ofReal_neg]
    calc
      (x : ℂ)-φ = (x : ℂ) - ((φ.re : ℂ)+(φ.im : ℂ)*Complex.I) := by rw [Complex.re_add_im]
      _ = _ := by ring
  simp_rw [hFsub]
  rw [intervalIntegral.integral_comp_sub_right F φ.re,zero_sub]
  rw [show (1 : ℝ)-φ.re = -φ.re+1 by ring,periodIntegral_constant F hF hP,hs]

def rotatingRadicand (e : ℝ) (z : ℂ) : ℂ :=
  1+(e : ℂ)*Complex.cos (4*(Real.pi : ℂ)*z)

def rotatingRadical (e : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log (rotatingRadicand e z)/2)

def rotatingNormalization (e : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.sqrt (1+e*Real.cos (4*Real.pi*s))

private theorem rotatingRadicand_real_pos {e : ℝ} (he : |e| < 1) (s : ℝ) :
    0 < 1+e*Real.cos (4*Real.pi*s) := by
  have hp : |e*Real.cos (4*Real.pi*s)| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith [neg_abs_le (e*Real.cos (4*Real.pi*s))]

private theorem rotatingRadical_real {e : ℝ} (he : |e| < 1) (s : ℝ) :
    rotatingRadical e (s : ℂ) = (Real.sqrt (1+e*Real.cos (4*Real.pi*s)) : ℂ) := by
  let x := 1+e*Real.cos (4*Real.pi*s)
  have hx : 0 < x := rotatingRadicand_real_pos he s
  have hcast : rotatingRadicand e (s : ℂ) = (x : ℂ) := by
    unfold rotatingRadicand x
    push_cast
    rfl
  unfold rotatingRadical
  rw [hcast]
  have hlog : Complex.log (x : ℂ)/2 = ((Real.log x/2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_log hx.le]
  rw [hlog,← Complex.ofReal_exp]
  congr 1
  apply (sq_eq_sq₀ (Real.exp_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hx.le,pow_two,← Real.exp_add,
    show Real.log x/2+Real.log x/2 = Real.log x by ring,Real.exp_log hx]

theorem rotatingNormalization_pos {e : ℝ} (he : |e| < 1) :
    0 < rotatingNormalization e := by
  unfold rotatingNormalization
  have hC : Continuous (fun s : ℝ => Real.sqrt (1+e*Real.cos (4*Real.pi*s))) := by fun_prop
  exact intervalIntegral.intervalIntegral_pos_of_pos (hC.intervalIntegrable _ _)
    (fun s => Real.sqrt_pos.mpr (rotatingRadicand_real_pos he s)) zero_lt_one

private theorem rotatingRadical_periodic (e : ℝ) (z : ℂ) :
    rotatingRadical e (z+1) = rotatingRadical e z := by
  unfold rotatingRadical rotatingRadicand
  rw [show 4*(Real.pi : ℂ)*(z+1) = 4*(Real.pi : ℂ)*z+(2 : ℕ)*(2*(Real.pi : ℂ)) by norm_num; ring,
    Complex.cos_add_nat_mul_two_pi]

private theorem rotatingRadical_analytic {e w : ℝ}
    (hstrip : ∀ z : ℂ, |z.im| < w → 0 < (rotatingRadicand e z).re) :
    DifferentiableOn ℂ (rotatingRadical e) {z | |z.im| < w} := by
  intro z hz
  have hr : DifferentiableAt ℂ (rotatingRadicand e) z := by unfold rotatingRadicand; fun_prop
  have h := Complex.differentiableAt_log ((Complex.mem_slitPlane_iff).mpr (Or.inl (hstrip z hz)))
  exact (Complex.differentiableAt_exp.comp z ((h.comp z hr).div_const 2)).differentiableWithinAt

def rotatingQuadratic (e : ℝ) (s x y : ℂ) : ℂ :=
  x^2+y^2+(e : ℂ)*((x^2-y^2)*Complex.cos (4*(Real.pi : ℂ)*s)+
    2*x*y*Complex.sin (4*(Real.pi : ℂ)*s))

theorem rotatingQuadratic_in_polar (e : ℝ) (s u φ : ℂ) :
    rotatingQuadratic e s (u*Complex.cos (2*(Real.pi : ℂ)*φ))
      (u*Complex.sin (2*(Real.pi : ℂ)*φ)) = u^2*rotatingRadicand e (s-φ) := by
  let v := 2*(Real.pi : ℂ)*φ
  have h : 4*(Real.pi : ℂ)*(s-φ) = 4*(Real.pi : ℂ)*s-2*v := by unfold v; ring
  unfold rotatingQuadratic rotatingRadicand
  rw [h,Complex.cos_sub,Complex.cos_two_mul',Complex.sin_two_mul]
  change (u*Complex.cos v)^2+(u*Complex.sin v)^2+_ = _
  linear_combination u^2*(Complex.sin_sq_add_cos_sq v)

theorem rotatingQuadratic_in_frame (e : ℝ) (s x y : ℂ) :
    let a := Complex.cos (2*(Real.pi : ℂ)*s)
    let b := Complex.sin (2*(Real.pi : ℂ)*s)
    rotatingQuadratic e s (a*x-b*y) (b*x+a*y) = (1+(e : ℂ))*x^2+(1-(e : ℂ))*y^2 := by
  let θ := 2*(Real.pi : ℂ)*s
  let a := Complex.cos θ
  let b := Complex.sin θ
  have hframe : a^2+b^2 = 1 := by
    rw [add_comm]
    exact Complex.sin_sq_add_cos_sq θ
  have hdouble : 4*(Real.pi : ℂ)*s = 2*θ := by unfold θ; ring
  change rotatingQuadratic e s (a*x-b*y) (b*x+a*y) = _
  unfold rotatingQuadratic
  rw [hdouble,Complex.cos_two_mul',Complex.sin_two_mul]
  change (a*x-b*y)^2+(b*x+a*y)^2+
    (e : ℂ)*(((a*x-b*y)^2-(b*x+a*y)^2)*(a^2-b^2)+
      2*(a*x-b*y)*(b*x+a*y)*(2*b*a)) = _
  calc
    _ = (a^2+b^2)*(x^2+y^2)+(e : ℂ)*(a^2+b^2)^2*(x^2-y^2) := by ring
    _ = _ := by rw [hframe]; ring

private theorem cosine_norm_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  unfold Complex.cos
  rw [neg_mul,norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
  calc
    _ ≤ ‖Complex.exp (z*Complex.I)‖+‖Complex.exp (-(z*Complex.I))‖ := norm_add_le _ _
    _ = Real.exp (-z.im)+Real.exp z.im := by simp [Complex.norm_exp,Complex.mul_re]
    _ ≤ _ := by
      have h₁ := Real.exp_le_exp.mpr (neg_le_abs z.im)
      have h₂ := Real.exp_le_exp.mpr (le_abs_self z.im)
      linarith

/-- Small anisotropy has a protected complex collar of any prescribed fixed width. -/
theorem rotatingRadicand_rightHalfPlane {e w : ℝ} (he : |e| * Real.exp (4*Real.pi*w) < 1)
    (z : ℂ) (hz : |z.im| < w) : 0 < (rotatingRadicand e z).re := by
  have harg : |(4*(Real.pi : ℂ)*z).im| = (4*Real.pi)*|z.im| := by
    simp [Complex.mul_im,abs_mul,Real.pi_pos.le]
  have harg' : |(4*(Real.pi : ℂ)*z).im| ≤ 4*Real.pi*w := by
    rw [harg]
    exact mul_le_mul_of_nonneg_left hz.le (by positivity)
  have hcos := (cosine_norm_le_exp_abs_im (4*(Real.pi : ℂ)*z)).trans (Real.exp_le_exp.mpr harg')
  have hnorm : ‖(e : ℂ)*Complex.cos (4*(Real.pi : ℂ)*z)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hcos (abs_nonneg e)).trans_lt he
  have hreal := Complex.abs_re_le_norm ((e : ℂ)*Complex.cos (4*(Real.pi : ℂ)*z))
  unfold rotatingRadicand
  rw [Complex.add_re,Complex.one_re]
  linarith [neg_abs_le (((e : ℂ)*Complex.cos (4*(Real.pi : ℂ)*z)).re)]

/-- The normalized rotating family has a common square-root action on
every protected complex polar chart, even when its aspect ratio changes. -/
theorem normalizedRotatingAction_mean {e w : ℝ} (he : |e| < 1) (φ r : ℂ)
    (hφ : |φ.im| < w) (hstrip : ∀ z : ℂ, |z.im| < w → 0 < (rotatingRadicand e z).re) :
    (∫ s in (0 : ℝ)..1, (r/(rotatingNormalization e : ℂ))*rotatingRadical e ((s : ℂ)-φ)) = r := by
  have h := periodicStrip_integral_translate (rotatingRadical e) φ hφ (rotatingRadical_analytic hstrip)
    (fun z _ => rotatingRadical_periodic e z)
  rw [intervalIntegral.integral_const_mul,h]
  simp_rw [rotatingRadical_real he]
  rw [intervalIntegral.integral_ofReal]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (rotatingNormalization_pos he).ne')

theorem normalizedRotatingRadical_sq {e w : ℝ} (s u φ r : ℂ)
    (hs : |(s-φ).im| < w) (hr : r^2 = -u^2)
    (hstrip : ∀ z : ℂ, |z.im| < w → 0 < (rotatingRadicand e z).re) :
    ((r/(rotatingNormalization e : ℂ))*rotatingRadical e (s-φ))^2 =
      -rotatingQuadratic e s (u*Complex.cos (2*(Real.pi : ℂ)*φ))
        (u*Complex.sin (2*(Real.pi : ℂ)*φ))/(rotatingNormalization e : ℂ)^2 := by
  have hz : rotatingRadicand e (s-φ) ≠ 0 := by
    intro hz
    have h := hstrip _ hs
    rw [hz,Complex.zero_re] at h
    exact (lt_irrefl 0) h
  have hsq : rotatingRadical e (s-φ)^2 = rotatingRadicand e (s-φ) := by
    unfold rotatingRadical
    rw [pow_two,← Complex.exp_add,
      show Complex.log (rotatingRadicand e (s-φ))/2+Complex.log (rotatingRadicand e (s-φ))/2 =
        Complex.log (rotatingRadicand e (s-φ)) by ring,Complex.exp_log hz]
  rw [mul_pow,div_pow,hr,hsq,rotatingQuadratic_in_polar]
  ring

theorem rotatingAspectRatio_injective {e₁ e₂ : ℝ} (h₁ : e₁ < 1) (h₂ : e₂ < 1) :
    (1+e₁)/(1-e₁) = (1+e₂)/(1-e₂) → e₁ = e₂ := by
  intro h
  have heq := (div_eq_div_iff (sub_ne_zero.mpr h₁.ne') (sub_ne_zero.mpr h₂.ne')).mp h
  linarith only [heq]

def mixedCosine (A s : ℝ) : ℝ := A*Real.cos (2*Real.pi*s)

/-- The mixed cosine amplitude is free when its mean is zero and the
normalized directional Schur action is fixed. -/
theorem varyingMixedAmplitude_commonRoot (A : ℝ) (E r : ℂ) (hr : r^2 = -E) :
    let q (s : ℝ) := r-(mixedCosine A s : ℂ)
    (∀ s, (q s+(mixedCosine A s : ℂ))^2+E = 0) ∧
      (∫ s in (0 : ℝ)..1, q s) = r ∧ mixedCosine A 0 = A := by
  dsimp only
  refine ⟨fun s => by rw [sub_add_cancel,hr,neg_add_cancel],?_,by simp [mixedCosine]⟩
  have hcos : (∫ s in (0 : ℝ)..1, Real.cos (2*Real.pi*s)) = 0 := by
    have hπ : 2*Real.pi ≠ 0 := by positivity
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) Real.cos hπ
    simpa only [mul_zero,mul_one,integral_cos,Real.sin_two_pi,
      Real.sin_zero,sub_zero,smul_zero] using h
  have hc : Continuous (mixedCosine A) := by unfold mixedCosine; fun_prop
  rw [intervalIntegral.integral_sub (f := fun _ => r) (g := fun s => (mixedCosine A s : ℂ))
      intervalIntegrable_const ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _),
    intervalIntegral.integral_ofReal]
  simp [mixedCosine,intervalIntegral.integral_const_mul,hcos]

end PeriodicAcoustic.R089
