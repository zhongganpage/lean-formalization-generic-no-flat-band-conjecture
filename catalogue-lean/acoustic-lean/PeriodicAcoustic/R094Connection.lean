import PeriodicAcoustic.Class20RealParametricIntegral
import PeriodicAcoustic.Class42WoundRateIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The ordinary connection of a moving medium phase, in coordinates
lifted to the real plane and with the exact period-one mean. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Interval

namespace PeriodicAcoustic.R094

abbrev Medium := ℝ → ℝ → ℝ → ℝ
abbrev Component := ℝ → ℝ → ℝ

def timeConnection (m θ : Medium) : Component := fun t x =>
  ∫ w in (0 : ℝ)..1, m t x w * deriv (fun r => θ r x w) t

def spaceConnection (m θ : Medium) : Component := fun t x =>
  ∫ w in (0 : ℝ)..1, m t x w * deriv (θ t · w) x

/-- Adding an ordinary origin shift changes the connection by its exact
gradient when the medium Jacobian has mean one. -/
theorem connection_origin_shift (m θ : Medium) (c : Component)
    (hm : ∀ t x, Continuous (m t x))
    (hmt : ∀ t x, (∫ w in (0 : ℝ)..1, m t x w) = 1)
    (hθt : ∀ t x w, DifferentiableAt ℝ (fun r => θ r x w) t)
    (hθx : ∀ t x w, DifferentiableAt ℝ (θ t · w) x)
    (hdθt : ∀ t x, Continuous (fun w => deriv (fun r => θ r x w) t))
    (hdθx : ∀ t x, Continuous (fun w => deriv (θ t · w) x))
    (hct : ∀ t x, DifferentiableAt ℝ (c · x) t)
    (hcx : ∀ t x, DifferentiableAt ℝ (c t) x) (t x : ℝ) :
    timeConnection m (fun t x w => θ t x w + c t x) t x =
      timeConnection m θ t x + deriv (c · x) t ∧
    spaceConnection m (fun t x w => θ t x w + c t x) t x =
      spaceConnection m θ t x + deriv (c t) x := by
  constructor
  · have hd (w : ℝ) : deriv (fun r => θ r x w + c r x) t =
        deriv (fun r => θ r x w) t + deriv (c · x) t :=
      ((hθt t x w).hasDerivAt.add (hct t x).hasDerivAt).deriv
    simp only [timeConnection, hd, mul_add]
    have hf : Continuous (fun w => m t x w * deriv (fun r => θ r x w) t) :=
      (hm t x).mul (hdθt t x)
    have hg : Continuous (fun w => m t x w * deriv (c · x) t) := (hm t x).mul continuous_const
    rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1),
      intervalIntegral.integral_mul_const, hmt, one_mul]
  · have hd (w : ℝ) : deriv (fun r => θ t r w + c t r) x =
        deriv (θ t · w) x + deriv (c t) x :=
      ((hθx t x w).hasDerivAt.add (hcx t x).hasDerivAt).deriv
    simp only [spaceConnection, hd, mul_add]
    have hf : Continuous (fun w => m t x w * deriv (θ t · w) x) :=
      (hm t x).mul (hdθx t x)
    have hg : Continuous (fun w => m t x w * deriv (c t) x) := (hm t x).mul continuous_const
    rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1),
      intervalIntegral.integral_mul_const, hmt, one_mul]

def mixedStretch (ε : ℝ) (g h : ℝ → ℝ) : Medium := fun t x w =>
  1 + ε * (g t * Real.cos (2 * Real.pi * w) + h x * Real.sin (2 * Real.pi * w))

def mixedPrimitive (ε : ℝ) (g h : ℝ → ℝ) : Medium := fun t x w =>
  ε / (2 * Real.pi) * (g t * Real.sin (2 * Real.pi * w) - h x * Real.cos (2 * Real.pi * w))

theorem mixedMedium_periodic (ε : ℝ) {g h : ℝ → ℝ}
    (hg : Function.Periodic g 1) (hh : Function.Periodic h 1) :
    ∀ t x w,
      mixedStretch ε g h (t + 1) x w = mixedStretch ε g h t x w ∧
      mixedStretch ε g h t (x + 1) w = mixedStretch ε g h t x w ∧
      mixedStretch ε g h t x (w + 1) = mixedStretch ε g h t x w ∧
      mixedPrimitive ε g h (t + 1) x w = mixedPrimitive ε g h t x w ∧
      mixedPrimitive ε g h t (x + 1) w = mixedPrimitive ε g h t x w ∧
      mixedPrimitive ε g h t x (w + 1) = mixedPrimitive ε g h t x w := by
  intro t x w
  simp only [mixedStretch, mixedPrimitive, hg t, hh x,
    show 2 * Real.pi * (w + 1) = 2 * Real.pi * w + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi, and_self]

theorem mixedStretch_pos (ε : ℝ) (g h : ℝ → ℝ) {G H : ℝ}
    (hg : ∀ t, |g t| ≤ G) (hh : ∀ x, |h x| ≤ H)
    (hsmall : |ε| * (G + H) < 1) (t x w : ℝ) : 0 < mixedStretch ε g h t x w := by
  have h1 : |g t * Real.cos (2 * Real.pi * w)| ≤ G := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by simpa using hg t)
  have h2 : |h x * Real.sin (2 * Real.pi * w)| ≤ H := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by simpa using hh x)
  have hbound := (abs_add_le _ _).trans (add_le_add h1 h2)
  have h' := mul_le_mul_of_nonneg_left hbound (abs_nonneg ε)
  rw [← abs_mul] at h'
  unfold mixedStretch
  linarith only [h', hsmall, neg_abs_le (ε * (g t * Real.cos (2 * Real.pi * w) +
    h x * Real.sin (2 * Real.pi * w))) ]

private theorem cosine_mean : (∫ w in (0 : ℝ)..1, Real.cos (2 * Real.pi * w)) = 0 := by
  have hp : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hp]
  simp [integral_cos]

private theorem sine_mean : (∫ w in (0 : ℝ)..1, Real.sin (2 * Real.pi * w)) = 0 := by
  have hp : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) hp]
  simp [integral_sin]

private theorem cos_sq_mean : (∫ w in (0 : ℝ)..1, Real.cos (2 * Real.pi * w)^2) = 1/2 := by
  have hp : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (f := fun s => Real.cos s ^ 2) hp]
  simp [integral_cos_sq]
  field_simp

private theorem sin_sq_mean : (∫ w in (0 : ℝ)..1, Real.sin (2 * Real.pi * w)^2) = 1/2 := by
  have hp : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (f := fun s => Real.sin s ^ 2) hp]
  simp [integral_sin_sq]
  field_simp

private theorem cross_mean :
    (∫ w in (0 : ℝ)..1, Real.sin (2 * Real.pi * w) * Real.cos (2 * Real.pi * w)) = 0 := by
  have hp : (4 : ℝ) * Real.pi ≠ 0 := by positivity
  have hSin : (∫ w in (0 : ℝ)..1, Real.sin (4 * Real.pi * w)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) hp]
    simp [integral_sin, show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add]
  have he (w : ℝ) : Real.sin (2 * Real.pi * w) * Real.cos (2 * Real.pi * w) =
      (1/2 : ℝ) * Real.sin (4 * Real.pi * w) := by
    rw [show 4 * Real.pi * w = 2 * (2 * Real.pi * w) by ring, Real.sin_two_mul]
    ring
  simp_rw [he, intervalIntegral.integral_const_mul, hSin, mul_zero]

theorem mixedStretch_mean_one (ε : ℝ) (g h : ℝ → ℝ) (t x : ℝ) :
    (∫ w in (0 : ℝ)..1, mixedStretch ε g h t x w) = 1 := by
  unfold mixedStretch
  rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous
    (fun w => ε * (g t * Real.cos (2 * Real.pi * w) + h x * Real.sin (2 * Real.pi * w)))).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous (fun w => g t * Real.cos (2 * Real.pi * w))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun w => h x * Real.sin (2 * Real.pi * w))).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp

theorem mixedPrimitive_is_primitive (ε : ℝ) (g h : ℝ → ℝ) (t x w : ℝ) :
    HasDerivAt (mixedPrimitive ε g h t x) (mixedStretch ε g h t x w - 1) w := by
  have hp : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hLinear : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) w := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul (2 * Real.pi)
  have hSin := (Real.hasDerivAt_sin _).comp w hLinear
  have hCos := (Real.hasDerivAt_cos _).comp w hLinear
  have he : ε / (2 * Real.pi) * (g t * (Real.cos (2 * Real.pi * w) * (2 * Real.pi)) -
      h x * (-Real.sin (2 * Real.pi * w) * (2 * Real.pi))) = mixedStretch ε g h t x w - 1 := by
    unfold mixedStretch
    field_simp [hp]
    ring
  unfold mixedPrimitive
  simpa only [he, Function.comp_apply, Pi.sub_apply] using
    ((hSin.const_mul (g t)).sub (hCos.const_mul (h x))).const_mul (ε / (2 * Real.pi))

theorem mixedPrimitive_mean_zero (ε : ℝ) (g h : ℝ → ℝ) (t x : ℝ) :
    (∫ w in (0 : ℝ)..1, mixedPrimitive ε g h t x w) = 0 := by
  unfold mixedPrimitive
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun w => g t * Real.sin (2 * Real.pi * w))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun w => h x * Real.cos (2 * Real.pi * w))).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp

private theorem connection_moment (a b d e : ℝ) :
    (∫ w in (0 : ℝ)..1,
      (1 + a * Real.cos (2 * Real.pi * w) + b * Real.sin (2 * Real.pi * w)) *
        (d * Real.sin (2 * Real.pi * w) + e * Real.cos (2 * Real.pi * w))) = (a * e + b * d) / 2 := by
  have h (w : ℝ) :
      (1 + a * Real.cos (2 * Real.pi * w) + b * Real.sin (2 * Real.pi * w)) *
        (d * Real.sin (2 * Real.pi * w) + e * Real.cos (2 * Real.pi * w)) =
      d * Real.sin (2 * Real.pi * w) + e * Real.cos (2 * Real.pi * w) +
        (a * d + b * e) * (Real.sin (2 * Real.pi * w) * Real.cos (2 * Real.pi * w)) +
        (a * e) * Real.cos (2 * Real.pi * w)^2 + (b * d) * Real.sin (2 * Real.pi * w)^2 := by
    ring
  simp_rw [h]
  repeat' rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [intervalIntegral.integral_const_mul, sine_mean, cosine_mean, cross_mean,
    cos_sq_mean, sin_sq_mean]
  ring

theorem mixedConnection_eq (ε : ℝ) {g h : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (t x : ℝ) :
    timeConnection (mixedStretch ε g h) (mixedPrimitive ε g h) t x =
      ε^2 / (4 * Real.pi) * (h x * deriv g t) ∧
    spaceConnection (mixedStretch ε g h) (mixedPrimitive ε g h) t x =
      -(ε^2 / (4 * Real.pi) * (g t * deriv h x)) := by
  have ht (w : ℝ) : deriv (fun r => mixedPrimitive ε g h r x w) t =
      (ε / (2 * Real.pi) * deriv g t) * Real.sin (2 * Real.pi * w) := by
    have hd := (((hg t).hasDerivAt.mul_const (Real.sin (2 * Real.pi * w))).sub_const
      (h x * Real.cos (2 * Real.pi * w))).const_mul (ε / (2 * Real.pi))
    unfold mixedPrimitive
    rw [hd.deriv]
    ring
  have hx (w : ℝ) : deriv (fun r => mixedPrimitive ε g h t r w) x =
      (-(ε / (2 * Real.pi) * deriv h x)) * Real.cos (2 * Real.pi * w) := by
    have hd := (((hh x).hasDerivAt.mul_const (Real.cos (2 * Real.pi * w))).const_sub
      (g t * Real.sin (2 * Real.pi * w))).const_mul (ε / (2 * Real.pi))
    unfold mixedPrimitive
    rw [hd.deriv]
    ring
  constructor
  · unfold timeConnection
    simp_rw [ht]
    have hm (w : ℝ) : mixedStretch ε g h t x w =
        1 + (ε * g t) * Real.cos (2 * Real.pi * w) + (ε * h x) * Real.sin (2 * Real.pi * w) := by
      unfold mixedStretch
      ring
    simp_rw [hm]
    have hei := connection_moment (ε * g t) (ε * h x) (ε / (2 * Real.pi) * deriv g t) 0
    simp only [zero_mul, add_zero] at hei
    rw [hei]
    ring
  · unfold spaceConnection
    simp_rw [hx]
    have hm (w : ℝ) : mixedStretch ε g h t x w =
        1 + (ε * g t) * Real.cos (2 * Real.pi * w) + (ε * h x) * Real.sin (2 * Real.pi * w) := by
      unfold mixedStretch
      ring
    simp_rw [hm]
    have hei := connection_moment (ε * g t) (ε * h x) 0 (-(ε / (2 * Real.pi) * deriv h x))
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hei
    rw [hei]
    ring

/-- The nonzero curvature is a fixed ordinary mean effect even though
the medium primitive is divided by the carrier in the physical chart. -/
theorem mixedConnection_curvature (ε : ℝ) {g h : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (t x : ℝ) :
    deriv (fun r => spaceConnection (mixedStretch ε g h) (mixedPrimitive ε g h) r x) t -
        deriv (fun r => timeConnection (mixedStretch ε g h) (mixedPrimitive ε g h) t r) x =
      -(ε^2 / (2 * Real.pi) * (deriv g t * deriv h x)) := by
  have e1 : (fun r => spaceConnection (mixedStretch ε g h) (mixedPrimitive ε g h) r x) =
      fun r => -(ε^2 / (4 * Real.pi) * (g r * deriv h x)) :=
    funext fun r => (mixedConnection_eq ε hg hh r x).2
  have e2 : (fun r => timeConnection (mixedStretch ε g h) (mixedPrimitive ε g h) t r) =
      fun r => ε^2 / (4 * Real.pi) * (h r * deriv g t) :=
    funext fun r => (mixedConnection_eq ε hg hh t r).1
  have hd1 : deriv (fun r => -(ε^2 / (4 * Real.pi) * (g r * deriv h x))) t =
      -(ε^2 / (4 * Real.pi) * (deriv g t * deriv h x)) :=
    ((((hg t).hasDerivAt.mul_const (deriv h x)).const_mul _).neg).deriv
  have hd2 : deriv (fun r => ε^2 / (4 * Real.pi) * (h r * deriv g t)) x =
      ε^2 / (4 * Real.pi) * (deriv h x * deriv g t) :=
    (((hh x).hasDerivAt.mul_const (deriv g t)).const_mul _).deriv
  rw [e1, e2, hd1, hd2]
  ring

theorem mixedConnection_has_nonzero_curvature {ε : ℝ} (hε : ε ≠ 0) {g h : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hgvar : ∃ a b, g a ≠ g b) (hhvar : ∃ a b, h a ≠ h b) :
    ∃ t x, deriv (fun r => spaceConnection (mixedStretch ε g h) (mixedPrimitive ε g h) r x) t -
        deriv (fun r => timeConnection (mixedStretch ε g h) (mixedPrimitive ε g h) t r) x ≠ 0 := by
  have eg : ∃ t, deriv g t ≠ 0 := by
    by_contra ht
    push Not at ht
    obtain ⟨a,b,hab⟩ := hgvar
    exact hab (is_const_of_deriv_eq_zero hg ht a b)
  have eh : ∃ x, deriv h x ≠ 0 := by
    by_contra ht
    push Not at ht
    obtain ⟨a,b,hab⟩ := hhvar
    exact hab (is_const_of_deriv_eq_zero hh ht a b)
  obtain ⟨t,ht⟩ := eg
  obtain ⟨x,hx⟩ := eh
  refine ⟨t,x,?_⟩
  rw [mixedConnection_curvature ε hg hh]
  exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hε) (by positivity)) (mul_ne_zero ht hx))

abbrev Smooth (A : Component) : Prop := ContDiff ℝ ∞ (Function.uncurry A)

private theorem timePartial_eq_fderiv {A : Component} (hA : Smooth A) (t x : ℝ) :
    deriv (A · x) t = fderiv ℝ (Function.uncurry A) (t,x) (1,0) := by
  have hPath : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hA.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t hPath).deriv

private theorem spacePartial_eq_fderiv {A : Component} (hA : Smooth A) (t x : ℝ) :
    deriv (A t) x = fderiv ℝ (Function.uncurry A) (t,x) (0,1) := by
  have hPath : HasDerivAt (fun s : ℝ => (t,s)) (0,1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hA.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x hPath).deriv

private theorem Smooth.timePartial {A : Component} (hA : Smooth A) :
    Smooth (fun t x => deriv (A · x) t) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (A · p.2) p.1)
  simp_rw [timePartial_eq_fderiv hA]
  exact ((contDiff_infty_iff_fderiv.mp hA).2).clm_apply contDiff_const

private theorem Smooth.spacePartial {A : Component} (hA : Smooth A) :
    Smooth (fun t x => deriv (A t) x) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (A p.1) p.2)
  simp_rw [spacePartial_eq_fderiv hA]
  exact ((contDiff_infty_iff_fderiv.mp hA).2).clm_apply contDiff_const

private theorem time_space_commute {A : Component} (hA : Smooth A) (t x : ℝ) :
    deriv (fun r => deriv (A r) x) t = deriv (fun r => deriv (A · r) t) x := by
  rw [timePartial_eq_fderiv hA.spacePartial, spacePartial_eq_fderiv hA.timePartial]
  have ht : Function.uncurry (fun t x => deriv (A · x) t) =
      (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry A) p (1,0)) := by
    funext p
    exact timePartial_eq_fderiv hA p.1 p.2
  have hx : Function.uncurry (fun t x => deriv (A t) x) =
      (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry A) p (0,1)) := by
    funext p
    exact spacePartial_eq_fderiv hA p.1 p.2
  rw [ht, hx]
  have hFd := ((contDiff_infty_iff_fderiv.mp hA).2.differentiable (by simp) (t,x)).hasFDerivAt
  have hEval (v : ℝ × ℝ) :
      fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry A) p v) (t,x) =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (Function.uncurry A)) (t,x)) := by
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (t,x) hFd).fderiv
  rw [hEval, hEval]
  exact (hA.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ (Function.uncurry A) (t,x)) (1,0) (0,1)

/-- Adding a gradient cannot eliminate nonzero ordinary curvature. -/
theorem closed_of_constant_after_origin_shift {A B c : Component}
    (hc : Smooth c) {a b : ℝ}
    (hAt : ∀ t x, A t x + deriv (c · x) t = a)
    (hBx : ∀ t x, B t x + deriv (c t) x = b) (t x : ℝ) :
    deriv (B · x) t = deriv (A t) x := by
  have hAt' : (fun r => A t r) = fun r => a - deriv (c · r) t := by
    funext r
    linarith only [hAt t r]
  have hBx' : (fun r => B r x) = fun r => b - deriv (c r) x := by
    funext r
    linarith only [hBx r x]
  have hd₁ := (((hc.spacePartial.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt).hasDerivAt
  have hd₂ := (((hc.timePartial.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).differentiableAt).hasDerivAt
  have hd₁' : HasDerivAt (fun r => deriv (c r) x) (deriv (fun r => deriv (c r) x) t) t := hd₁
  have hd₂' : HasDerivAt (fun r => deriv (c · r) t) (deriv (fun r => deriv (c · r) t) x) x := hd₂
  have e₁ : deriv (fun r => b - deriv (c r) x) t = -deriv (fun r => deriv (c r) x) t :=
    (hd₁'.const_sub b).deriv
  have e₂ : deriv (fun r => a - deriv (c · r) t) x = -deriv (fun r => deriv (c · r) t) x :=
    (hd₂'.const_sub a).deriv
  change deriv (fun r => B r x) t = deriv (fun r => A t r) x
  rw [hAt', hBx', e₁, e₂, time_space_commute hc]

private theorem timeDeriv_interval (B : Component) (hB : Smooth B) (t x : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..x, B r s) (∫ s in (0 : ℝ)..x, deriv (B · s) t) t := by
  let F (r s : ℝ) := B r (x * s)
  let D (r s : ℝ) := deriv (B · (x * s)) r
  have hCompose : Continuous (fun p : ℝ × ℝ => (p.1, x * p.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hF : Continuous (Function.uncurry F) := hB.continuous.comp hCompose
  have hD : Continuous (Function.uncurry D) := hB.timePartial.continuous.comp hCompose
  have hd (r : ℝ) (_ : r ∈ (univ : Set ℝ)) (s : ℝ) :
      HasDerivAt (fun a => F a s) (D r s) r := by
    have hBAt : DifferentiableAt ℝ (Function.uncurry B) (r, x * s) :=
      (hB.differentiable (by simp)) _
    have hDiff : DifferentiableAt ℝ (fun a => B a (x * s)) r := by
      change DifferentiableAt ℝ ((Function.uncurry B) ∘ fun a : ℝ => (a, x * s)) r
      exact (hBAt.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r (x*s)))).differentiableAt
    exact hDiff.hasDerivAt
  have h' := Class20.hasDerivAt_real_parametricUnitIntegral isOpen_univ hF.continuousOn
    hD.continuousOn hd (mem_univ t)
  have e₁ (r : ℝ) : x * ∫ s in (0 : ℝ)..1, F r s = ∫ s in (0 : ℝ)..x, B r s := by
    simpa only [smul_eq_mul, mul_zero, mul_one, F] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (B r) (c := x))
  have e₂ : x * ∫ s in (0 : ℝ)..1, D t s = ∫ s in (0 : ℝ)..x, deriv (B · s) t := by
    simpa only [smul_eq_mul, mul_zero, mul_one, D] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun s => deriv (B · s) t) (c := x))
  simpa only [e₁, e₂] using h'.const_mul x

/-- The normalized potential of a closed ordinary connection, obtained
by integrating along the coordinate rectangle. -/
def normalizedPotential (A B : Component) (t x : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, A s 0) + (∫ s in (0 : ℝ)..x, B t s) -
    t * (∫ s in (0 : ℝ)..1, A s 0) - x * (∫ s in (0 : ℝ)..1, B 0 s)

theorem normalizedPotential_smooth (A B : Component) (hA : Smooth A) (hB : Smooth B) :
    Smooth (normalizedPotential A B) := by
  have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ => A p.2 0) :=
    hA.comp (contDiff_snd.prodMk contDiff_const)
  have hMap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((0 : ℝ), p.1)) :=
    contDiff_const.prodMk contDiff_fst
  have hi := (Class42.contDiff_parameterIntervalIntegral_to _ ha).comp hMap
  have h₁ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.1, A s 0) := hi
  have h₂ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, B p.1 s) :=
    Class42.contDiff_parameterIntervalIntegral_to _ hB
  exact ((h₁.add h₂).sub (contDiff_fst.mul contDiff_const)).sub (contDiff_snd.mul contDiff_const)

theorem closedConnection_normalizes (A B : Component) (hA : Smooth A) (hB : Smooth B)
    (hAt : ∀ x, Function.Periodic (A · x) 1) (hBt : ∀ x, Function.Periodic (B · x) 1)
    (hAx : ∀ t, Function.Periodic (A t) 1) (hBx : ∀ t, Function.Periodic (B t) 1)
    (hClosed : ∀ t x, deriv (B · x) t = deriv (A t) x) :
    Smooth (normalizedPotential A B) ∧
      (∀ x, Function.Periodic (normalizedPotential A B · x) 1) ∧
      (∀ t, Function.Periodic (normalizedPotential A B t) 1) ∧
      (∀ t x, HasDerivAt (normalizedPotential A B · x)
        (A t x - ∫ s in (0 : ℝ)..1, A s 0) t) ∧
      (∀ t x, HasDerivAt (normalizedPotential A B t)
        (B t x - ∫ s in (0 : ℝ)..1, B 0 s) x) := by
  have hBc (t : ℝ) : Continuous (B t) := hB.continuous.comp (continuous_const.prodMk continuous_id)
  have hA0 : Continuous (A · 0) := hA.continuous.comp (continuous_id.prodMk continuous_const)
  have hFTC (t x : ℝ) : (∫ s in (0 : ℝ)..x, deriv (B · s) t) = A t x - A t 0 := by
    simp_rw [hClosed]
    apply intervalIntegral.integral_deriv_eq_sub
    · intro s _
      exact ((hA.differentiable (by simp) (t,s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))).differentiableAt
    · exact (hA.spacePartial.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 x
  have hBMean (t : ℝ) : (∫ s in (0 : ℝ)..1, B t s) = ∫ s in (0 : ℝ)..1, B 0 s := by
    have hD (r : ℝ) := timeDeriv_interval B hB r 1
    have hZ (r : ℝ) : (∫ s in (0 : ℝ)..1, deriv (B · s) r) = 0 := by
      rw [hFTC, show A r 1 = A r 0 from by simpa only [zero_add] using hAx r 0, sub_self]
    exact is_const_of_deriv_eq_zero (fun r => (hD r).differentiableAt)
      (fun r => (hD r).deriv.trans (hZ r)) t 0
  refine ⟨normalizedPotential_smooth A B hA hB, ?_, ?_, ?_, ?_⟩
  · intro x t
    change normalizedPotential A B (t + 1) x = normalizedPotential A B t x
    unfold normalizedPotential
    rw [(hAt 0).intervalIntegral_add_eq_add 0 t hA0.intervalIntegrable]
    have hBsame (s : ℝ) : B (t + 1) s = B t s := hBt s t
    simp only [hBsame, zero_add]
    ring
  · intro t x
    unfold normalizedPotential
    rw [(hBx t).intervalIntegral_add_eq_add 0 x (hBc t).intervalIntegrable, zero_add, hBMean]
    ring
  · intro t x
    have h1 := intervalIntegral.integral_hasDerivAt_right (hA0.intervalIntegrable 0 t)
      hA0.aestronglyMeasurable.stronglyMeasurableAtFilter hA0.continuousAt
    have h2 := timeDeriv_interval B hB t x
    rw [hFTC] at h2
    have h3 := (hasDerivAt_id t).mul_const (∫ s in (0 : ℝ)..1, A s 0)
    have hd := ((h1.add h2).sub h3).sub_const (x * ∫ s in (0 : ℝ)..1, B 0 s)
    have he : A t 0 + (A t x - A t 0) - 1 * ∫ s in (0 : ℝ)..1, A s 0 =
        A t x - ∫ s in (0 : ℝ)..1, A s 0 := by ring
    unfold normalizedPotential
    simpa only [id_eq, he, Pi.add_apply, Pi.sub_apply] using hd
  · intro t x
    have h1 := intervalIntegral.integral_hasDerivAt_right ((hBc t).intervalIntegrable 0 x)
      (hBc t).aestronglyMeasurable.stronglyMeasurableAtFilter (hBc t).continuousAt
    have h2 := (hasDerivAt_id x).mul_const (∫ s in (0 : ℝ)..1, B 0 s)
    have hd := (((h1.const_add (∫ s in (0 : ℝ)..t, A s 0)).sub_const
      (t * ∫ s in (0 : ℝ)..1, A s 0)).sub h2)
    have he : ((fun r => (∫ s in (0 : ℝ)..t, A s 0) + (∫ s in (0 : ℝ)..r, B t s) -
        t * (∫ s in (0 : ℝ)..1, A s 0)) - (fun r => r * ∫ s in (0 : ℝ)..1, B 0 s)) =
        normalizedPotential A B t := rfl
    simpa only [id_eq, one_mul, he] using hd

theorem mixedConnection_no_stationary_origin {ε : ℝ} (hε : ε ≠ 0) {g h : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hgvar : ∃ a b, g a ≠ g b) (hhvar : ∃ a b, h a ≠ h b)
    {c : Component} (hc : Smooth c) :
    ¬ ∃ a b : ℝ,
      (∀ t x, timeConnection (mixedStretch ε g h) (mixedPrimitive ε g h) t x + deriv (c · x) t = a) ∧
      (∀ t x, spaceConnection (mixedStretch ε g h) (mixedPrimitive ε g h) t x + deriv (c t) x = b) := by
  rintro ⟨a,b,hAt,hBx⟩
  obtain ⟨t,x,hnonzero⟩ := mixedConnection_has_nonzero_curvature hε hg hh hgvar hhvar
  exact hnonzero (sub_eq_zero.mpr (closed_of_constant_after_origin_shift hc hAt hBx t x))

/-- Averaging the medium connection against `m P_b` over the independent
medium and active angle gives the ordinary connection, since the
normalized active derivative `P_b` has mean one. -/
theorem normalized_active_weighted_mean (m θ : Medium) (P : ℝ → ℝ)
    (hP : (∫ v in (0 : ℝ)..1, P v) = 1) (t x : ℝ) :
    (∫ v in (0 : ℝ)..1, P v * timeConnection m θ t x) = timeConnection m θ t x ∧
    (∫ v in (0 : ℝ)..1, P v * spaceConnection m θ t x) = spaceConnection m θ t x := by
  simp only [intervalIntegral.integral_mul_const, hP, one_mul, and_self]

/-- The physical medium connection has exactly the inverse-medium-carrier
factor, including after taking its ordinary curvature. -/
theorem mixedConnection_physical_curvature (ε Q : ℝ) {g h : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (t x : ℝ) :
    deriv (fun r => spaceConnection (mixedStretch ε g h) (mixedPrimitive ε g h) r x / Q) t -
        deriv (fun r => timeConnection (mixedStretch ε g h) (mixedPrimitive ε g h) t r / Q) x =
      -(ε^2 / (2 * Real.pi) * (deriv g t * deriv h x)) / Q := by
  simp only [deriv_div_const, ← sub_div, mixedConnection_curvature ε hg hh]

/-- Exact retained longitudinal Fourier divisor of the active primitive
in the original native variables of Class 442. -/
def dividedActiveCoefficient (N Q : ℝ) (l j n : ℤ) (b : ℂ) : ℂ :=
  b / (((2 * Real.pi * ((l : ℝ) + Q * (j : ℝ) + N * (n : ℝ)) : ℝ) : ℂ) * Complex.I)

theorem retained_active_divisor_lower {N Q : ℝ} (hN : 0 < N) (hQ : 0 ≤ Q) {l j n : ℤ}
    (hn : n ≠ 0) (hKeep : |(l : ℝ)| + Q * |(j : ℝ)| ≤ N * |(n : ℝ)| / 2) :
    N / 2 ≤ |(l : ℝ) + Q * (j : ℝ) + N * (n : ℝ)| := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    by_cases hp : 0 ≤ n
    · rw [abs_of_nonneg (by exact_mod_cast hp)]
      exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    · rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge hp))]
      exact_mod_cast (show (1 : ℤ) ≤ -n by omega)
  have hReverse : N * |(n : ℝ)| ≤
      |(l : ℝ) + Q * (j : ℝ) + N * (n : ℝ)| + (|(l : ℝ)| + Q * |(j : ℝ)|) := by
    have hTriangle := abs_sub ((l : ℝ) + Q * (j : ℝ) + N * (n : ℝ)) ((l : ℝ) + Q * (j : ℝ))
    rw [show (l : ℝ) + Q * (j : ℝ) + N * (n : ℝ) - ((l : ℝ) + Q * (j : ℝ)) = N * (n : ℝ) by ring]
      at hTriangle
    rw [abs_mul, abs_of_nonneg hN.le] at hTriangle
    have he := abs_add_le (l : ℝ) (Q * (j : ℝ))
    rw [abs_mul, abs_of_nonneg hQ] at he
    linarith only [hTriangle, he]
  linarith only [hKeep, hReverse, mul_le_mul_of_nonneg_left hn1 hN.le]

theorem dividedActiveCoefficient_norm_le {N Q : ℝ} (hN : 0 < N) (hQ : 0 ≤ Q) {l j n : ℤ}
    (hn : n ≠ 0) (hKeep : |(l : ℝ)| + Q * |(j : ℝ)| ≤ N * |(n : ℝ)| / 2) (b : ℂ) :
    ‖dividedActiveCoefficient N Q l j n b‖ ≤ ‖b‖ / (Real.pi * N) := by
  have h := retained_active_divisor_lower hN hQ hn hKeep
  unfold dividedActiveCoefficient
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Real.pi)]

/-- Absolute native Fourier budgets, with any nonnegative analytic
strip weights, gain the factor `N⁻¹`. The coefficient array can already
include a prescribed ordinary derivative multiplier, since it commutes
with this Fourier division. This is the quantitative estimate invoked
for the active primitive in R094. -/
theorem activePrimitive_native_bound {ι : Type*} (s : Finset ι) {N Q : ℝ} (hN : 0 < N)
    (hQ : 0 ≤ Q) (l j n : ι → ℤ) (b : ι → ℂ) (weight : ι → ℝ)
    (hWeight : ∀ i ∈ s, 0 ≤ weight i) (hn : ∀ i ∈ s, n i ≠ 0)
    (hKeep : ∀ i ∈ s, |(l i : ℝ)| + Q * |(j i : ℝ)| ≤ N * |(n i : ℝ)| / 2) :
    (∑ i ∈ s, weight i * ‖dividedActiveCoefficient N Q (l i) (j i) (n i) (b i)‖) ≤
        (∑ i ∈ s, weight i * ‖b i‖) / (Real.pi * N) := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun i hi => by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (dividedActiveCoefficient_norm_le hN hQ (hn i hi)
      (hKeep i hi) (b i)) (hWeight i hi))

#print axioms connection_origin_shift
#print axioms mixedConnection_curvature
#print axioms closedConnection_normalizes
#print axioms mixedConnection_no_stationary_origin
#print axioms mixedConnection_physical_curvature
#print axioms activePrimitive_native_bound

end PeriodicAcoustic.R094
