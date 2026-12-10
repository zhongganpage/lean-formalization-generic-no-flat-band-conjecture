import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Angular shifts under the exact diagonal time gauge of Remark 091. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Interval Topology

namespace PeriodicAcoustic.R091

def timeGauge (M h : ℝ) (ψ : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (↑(M/h) : ℂ) * ψ)

def gaugeLogRatio (M h : ℝ) (left right : ℂ) : ℝ :=
  Real.log ‖timeGauge M h left / timeGauge M h right‖

theorem timeGauge_ne_zero (M h : ℝ) (ψ : ℂ) : timeGauge M h ψ ≠ 0 :=
  Complex.exp_ne_zero _

theorem gaugeLogRatio_eq (M h : ℝ) (left right : ℂ) :
    gaugeLogRatio M h left right = (M/h)*(left.im-right.im) := by
  rw [gaugeLogRatio,timeGauge,timeGauge,← Complex.exp_sub,Complex.norm_exp,Real.log_exp]
  simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- A diagonal gauge changes a hop only by the ratio at its two ends. -/
theorem conjugatedHop_eq_zero_iff {ι : Type*} (M h : ℝ) (ψ : ι → ℂ)
    (K : ι → ι → ℂ) (i j : ι) :
    K i j * (timeGauge M h (ψ i) / timeGauge M h (ψ j)) = 0 ↔ K i j = 0 := by
  exact mul_eq_zero.trans (or_iff_left (div_ne_zero (timeGauge_ne_zero _ _ _) (timeGauge_ne_zero _ _ _)))

/-- The signed logarithm converges to the imaginary directional derivative
of the gauge phase with the exact prefactor. -/
theorem tendsto_gaugeLogRatio {ψ : ℝ → ℂ} {L : ℂ} (M : ℝ)
    (hψ : HasDerivAt ψ L 0) :
    Tendsto (fun h => gaugeLogRatio M h (ψ 0) (ψ h)) (𝓝[>] (0 : ℝ)) (𝓝 (-M*L.im)) := by
  have hIm : HasDerivAt (fun h => (ψ h).im) L.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hψ
  have h := hIm.tendsto_slope_zero_right.const_mul (-M)
  apply h.congr
  intro h
  rw [gaugeLogRatio_eq]
  simp only [zero_add,smul_eq_mul,div_eq_mul_inv]
  ring

/-- Taking the larger of the opposite hops realizes the absolute
logarithmic rate. -/
theorem tendsto_oppositeHops_logRatio {ψ : ℝ → ℂ} {L : ℂ} (M : ℝ)
    (hψ : HasDerivAt ψ L 0) :
    Tendsto (fun h => max (gaugeLogRatio M h (ψ 0) (ψ h))
      (gaugeLogRatio M h (ψ 0) (ψ (-h)))) (𝓝[>] (0 : ℝ)) (𝓝 |M*L.im|) := by
  have hneg : HasDerivAt (fun h => ψ (-h)) (-L) 0 := by
    have hψ' : HasDerivAt ψ L (-(0 : ℝ)) := by rwa [neg_zero]
    have hh := hψ'.scomp 0 (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using hh
  have h := (tendsto_gaugeLogRatio M hψ).max (tendsto_gaugeLogRatio M hneg)
  simpa only [neg_zero,Complex.neg_im,mul_neg,neg_mul,neg_neg,abs_eq_max_neg,max_comm] using h

theorem eventually_oneHop_amplification {ψ : ℝ → ℂ} {L : ℂ} (M : ℝ)
    (hψ : HasDerivAt ψ L 0) {c : ℝ} (hc : c < |M*L.im|) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Real.exp c ≤
      max ‖timeGauge M h (ψ 0) / timeGauge M h (ψ h)‖
        ‖timeGauge M h (ψ 0) / timeGauge M h (ψ (-h))‖ := by
  have h := (tendsto_oppositeHops_logRatio M hψ).eventually_const_lt hc
  filter_upwards [h] with h hh
  have hp (x : ℝ) : 0 < ‖timeGauge M h (ψ 0)/timeGauge M h (ψ x)‖ :=
    norm_pos_iff.mpr (div_ne_zero (timeGauge_ne_zero M h (ψ 0)) (timeGauge_ne_zero M h (ψ x)))
  rcases lt_max_iff.mp hh with h₁ | h₂
  · exact ((Real.lt_log_iff_exp_lt (hp h)).mp h₁).le.trans (le_max_left _ _)
  · exact ((Real.lt_log_iff_exp_lt (hp (-h))).mp h₂).le.trans (le_max_right _ _)

/-- A logarithmic bound for both hops forces the normalized directional
logarithmic rate to vanish. It includes polynomial bounds on the norms. -/
theorem limit_eq_zero_of_logarithmic_bound {u : ℕ → ℝ} {L C p : ℝ}
    (hlim : Tendsto (fun n => u n/(n : ℝ)) atTop (𝓝 L))
    (hbound : ∀ᶠ n in atTop, |u n| ≤ C+p*Real.log (1+(n : ℝ))) : L = 0 := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hX := tendsto_atTop_add_const_left _ (1 : ℝ) hN
  have hLog : Tendsto (fun n : ℕ => Real.log (1+(n : ℝ))/(n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hX
    have hAdd (n : ℕ) : 1+(n : ℝ)+ -1 = (n : ℝ) := by ring
    simpa only [Function.comp_def,pow_one,one_mul,hAdd] using h
  have hC : Tendsto (fun n : ℕ => C/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hR : Tendsto (fun n : ℕ => (C+p*Real.log (1+(n : ℝ)))/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using hC.add (hLog.const_mul p)
  have hLe : ∀ᶠ n in atTop, |u n/(n : ℝ)| ≤ (C+p*Real.log (1+(n : ℝ)))/(n : ℝ) := by
    filter_upwards [hbound] with n hn
    rw [abs_div,abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto hlim.abs hR hLe) (abs_nonneg _))

/-- If the normalized hop vectors converge, a polynomial bound on the
two gauge ratios forces a real derivative in the limiting direction. -/
theorem fastDerivative_im_zero_of_logarithmic_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : E →L[ℂ] ℂ)
    {g : ℕ → E} {e : E}
    (hg : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ) • g n) atTop (𝓝 e))
    {Λ C p : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ᶠ n in atTop, 2*Real.pi*Λ * |(D (g n)).im| ≤ C+p*Real.log (1+(n : ℝ))) :
    (D e).im = 0 := by
  let s := 2*Real.pi*Λ
  have hs : 0 < s := by unfold s; positivity
  have hD : Tendsto (fun n : ℕ => (D ((((n : ℝ)⁻¹ : ℝ) : ℂ) • g n)).im) atTop (𝓝 (D e).im) :=
    ((Complex.imCLM.continuous.tendsto (D e)).comp (D.continuous.tendsto e)).comp hg
  have h := hD.const_mul s
  have hlim : Tendsto (fun n => s*(D (g n)).im/(n : ℝ)) atTop (𝓝 (s*(D e).im)) := by
    simpa only [map_smul,smul_eq_mul,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,div_eq_mul_inv,mul_left_comm,mul_assoc,
      mul_comm] using h
  have hzero := limit_eq_zero_of_logarithmic_bound hlim (by
    simpa only [abs_mul,abs_of_pos hs,s] using hbound)
  exact (mul_eq_zero.mp hzero).resolve_left hs.ne'

set_option maxHeartbeats 700000 in
/-- Along the physical displacement `2π h d g`, the larger signed
logarithmic gain tends to `2πΛ` times the magnitude of the imaginary
directional derivative. -/
theorem tendsto_physicalHop_logRatio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ψ : E → ℂ} {D : E →L[ℂ] ℂ} {μ : E} (hψ : HasFDerivAt ψ D μ)
    (g : E) {M d Λ : ℝ} (hΛ : 0 < Λ) (hMd : M*d = Λ) :
    let f := fun h : ℝ => ψ (μ+(((2*Real.pi*d*h : ℝ)) : ℂ) • g)
    Tendsto (fun h => max (gaugeLogRatio M h (f 0) (f h))
      (gaugeLogRatio M h (f 0) (f (-h)))) (𝓝[>] (0 : ℝ)) (𝓝 (2*Real.pi*Λ * |(D g).im|)) := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  let a := 2*Real.pi*d
  have hline : HasDerivAt (fun h : ℝ => μ+(a*h) • g) (a • g) 0 := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul a).smul_const g).const_add μ
  have hd : HasDerivAt (fun h : ℝ => ψ (μ+(a*h) • g)) (a • D g) 0 := by
    have hF := hψ.restrictScalars ℝ
    have hF' : HasFDerivAt ψ (D.restrictScalars ℝ) (μ+(a*0) • g) := by
      simpa only [mul_zero,zero_smul,add_zero] using hF
    have heval : (D.restrictScalars ℝ) (a • g) = a • D g := by
      rw [map_smul]
      rfl
    have hc := hF'.comp_hasDerivAt 0 hline
    change HasDerivAt (fun h : ℝ => ψ (μ+(a*h) • g)) ((D.restrictScalars ℝ) (a • g)) 0 at hc
    rwa [heval] at hc
  have he : |M*(a • D g).im| = 2*Real.pi*Λ * |(D g).im| := by
    simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
    rw [show M*(a*(D g).im) = (2*Real.pi*(M*d))*(D g).im by unfold a; ring]
    rw [hMd,abs_mul,abs_of_pos (by positivity)]
  have hlim := tendsto_oppositeHops_logRatio M hd
  rwa [he] at hlim

def timeCos (t : ℝ) : ℝ := Real.cos (2*Real.pi*t)

def rootRadicand (δ L u t : ℝ) : ℝ := (1+δ*timeCos t)*u^2-L^2

def rootImag (δ L u t : ℝ) : ℝ := Real.sqrt (rootRadicand δ L u t)

def rootMomentumDerivative (δ L u t : ℝ) : ℝ :=
  (1+δ*timeCos t)*u / rootImag δ L u t

theorem hasDerivAt_rootImag {δ L u t : ℝ} (h : 0 < rootRadicand δ L u t) :
    HasDerivAt (fun u => rootImag δ L u t) (rootMomentumDerivative δ L u t) u := by
  have hr : HasDerivAt (fun u : ℝ => rootRadicand δ L u t)
      ((1+δ*timeCos t)*(2*u)) u := by
    simpa [rootRadicand,id_eq,Pi.pow_apply] using
      (((hasDerivAt_id u).pow 2).const_mul (1+δ*timeCos t)).sub_const (L^2)
  have hh := hr.sqrt h.ne'
  convert hh using 1 <;> try rfl
  unfold rootMomentumDerivative rootImag
  field_simp [ne_of_gt (Real.sqrt_pos.mpr h)]

def rootVariationAmplitude (L u : ℝ) : ℝ :=
  u*(u^2/2-L^2) / (Real.sqrt (u^2-L^2))^3

/-- The mixed perturbation and momentum derivative of the selected
square-root branch for the cosine example. -/
theorem hasDerivAt_rootMomentumDerivative_zero {L u : ℝ} (h : 0 < u^2-L^2) (t : ℝ) :
    HasDerivAt (fun δ => rootMomentumDerivative δ L u t)
      (timeCos t * rootVariationAmplitude L u) 0 := by
  let A := u^2-L^2
  let s := Real.sqrt A
  have hs : s^2 = A := Real.sq_sqrt h.le
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have ha : rootRadicand 0 L u t = A := by simp [rootRadicand,A]
  have hr : HasDerivAt (fun δ => rootRadicand δ L u t) (timeCos t*u^2) 0 := by
    unfold rootRadicand
    simpa only [id_eq,one_mul] using ((((hasDerivAt_id 0).mul_const (timeCos t)).const_add 1)
      |>.mul_const (u^2)).sub_const (L^2)
  have hn : HasDerivAt (fun δ => (1+δ*timeCos t)*u) (timeCos t*u) 0 := by
    simpa only [id_eq,one_mul] using
      (((hasDerivAt_id 0).mul_const (timeCos t)).const_add 1).mul_const u
  have hd := hn.div (hr.sqrt (by simpa only [ha] using h.ne')) (by simpa only [ha] using hs0)
  convert hd using 1 <;> try rfl
  simp only [rootVariationAmplitude,ha,zero_mul,add_zero,one_mul]
  change timeCos t * (u*(u^2/2-L^2)/s^3) =
    (timeCos t*u*s-u*(timeCos t*u^2/(2*s)))/s^2
  field_simp [hs0]
  rw [hs]
  dsimp only [A]
  ring

theorem rootVariationAmplitude_ne_zero {L u τ : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≠ L) (hu : u^2 = L^2+τ^2) :
    rootVariationAmplitude L u ≠ 0 := by
  have hu0 : u ≠ 0 := by intro he; rw [he,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hu; nlinarith
  have hx : u^2/2-L^2 ≠ 0 := by
    intro he
    have h : τ^2 = L^2 := by linarith only [hu,he]
    exact hτL ((sq_eq_sq₀ hτ.le hL.le).mp h)
  have hs : 0 < u^2-L^2 := by nlinarith only [hu,sq_pos_of_pos hτ]
  exact div_ne_zero (mul_ne_zero hu0 hx) (pow_ne_zero _ (Real.sqrt_pos.mpr hs).ne')

private theorem continuous_slice_of_joint {s : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (s ×ˢ univ)) {x : ℝ} (hx : x ∈ s) :
    Continuous (f x) := by
  apply continuousOn_univ.mp
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hx,mem_univ _⟩)

private theorem hasDerivAt_interval_of_continuous_partials {s : Set ℝ} (hs : IsOpen s) {x : ℝ}
    (hx : x ∈ s) (f f' : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (s ×ˢ univ))
    (hf' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (s ×ˢ univ))
    (hD : ∀ y ∈ s, ∀ t, HasDerivAt (fun z => f z t) (f' y t) y) (a b : ℝ) :
    HasDerivAt (fun y => ∫ t in a..b, f y t) (∫ t in a..b, f' x t) x := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let B := Metric.closedBall x (r/2)
  have hBs : B ⊆ s := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hc : IsCompact (B ×ˢ [[a,b]]) := (isCompact_closedBall _ _).prod isCompact_uIcc
  have hsub : B ×ˢ [[a,b]] ⊆ s ×ˢ univ := fun p hp => ⟨hBs hp.1,mem_univ _⟩
  have hxB : x ∈ B := Metric.mem_closedBall_self (by positivity)
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn
    ⟨(x,a),hxB,left_mem_uIcc⟩ ((hf'.mono hsub).norm)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := B) (F := f) (F' := f') (bound := fun _ => ‖f' p.1 p.2‖)
    (Metric.closedBall_mem_nhds _ (half_pos hr))
    (mem_of_superset (hs.mem_nhds hx) fun y hy =>
      (continuous_slice_of_joint hf hy).aestronglyMeasurable)
    ((continuous_slice_of_joint hf hx).intervalIntegrable _ _)
    (continuous_slice_of_joint hf' hx).aestronglyMeasurable
    (Eventually.of_forall fun t ht y hy => isMaxOn_iff.mp hmax (y,t) ⟨hy,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ y hy => hD y (hBs hy) t)).2

private theorem rootRadicand_pos_of_margin {δ L u : ℝ}
    (h : 0 < (1-|δ|)*u^2-L^2) (t : ℝ) : 0 < rootRadicand δ L u t := by
  have habs : |δ*timeCos t| ≤ |δ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg δ) (Real.abs_cos_le_one _)
  have hbound : 1-|δ| ≤ 1+δ*timeCos t := by linarith only [neg_abs_le (δ*timeCos t),habs]
  exact h.trans_le (sub_le_sub_right (mul_le_mul_of_nonneg_right hbound (sq_nonneg u)) _)

def rootPrimitive (δ L u t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, rootImag δ L u s) - t*(∫ s in (0 : ℝ)..1, rootImag δ L u s)

def rootMomentumPrimitive (δ L u t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, rootMomentumDerivative δ L u s) -
     t*(∫ s in (0 : ℝ)..1, rootMomentumDerivative δ L u s)

theorem hasDerivAt_rootPrimitive_momentum {δ L u : ℝ}
    (h : 0 < (1-|δ|)*u^2-L^2) (t : ℝ) :
    HasDerivAt (fun u => rootPrimitive δ L u t) (rootMomentumPrimitive δ L u t) u := by
  let S := {v : ℝ | 0 < (1-|δ|)*v^2-L^2}
  have hS : IsOpen S := isOpen_lt continuous_const (by fun_prop)
  have hfu : Continuous (fun p : ℝ × ℝ => rootImag δ L p.1 p.2) := by
    unfold rootImag rootRadicand timeCos
    fun_prop
  have hdu : ContinuousOn (fun p : ℝ × ℝ => rootMomentumDerivative δ L p.1 p.2) (S ×ˢ univ) := by
    unfold rootMomentumDerivative timeCos
    apply ContinuousOn.div (by fun_prop) hfu.continuousOn
    intro p hp
    exact (Real.sqrt_pos.mpr (rootRadicand_pos_of_margin hp.1 p.2)).ne'
  have hDiff (v : ℝ) (hv : v ∈ S) (b : ℝ) :
      HasDerivAt (fun z => rootImag δ L z b) (rootMomentumDerivative δ L v b) v :=
    hasDerivAt_rootImag (rootRadicand_pos_of_margin hv b)
  have hI := hasDerivAt_interval_of_continuous_partials hS h (rootImag δ L)
    (rootMomentumDerivative δ L) hfu.continuousOn hdu hDiff 0
  exact (hI t).sub ((hI 1).const_mul t)

private theorem integral_reflection_primitive_mean_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hsym : ∀ t, f (1-t) = f t) :
    (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, f s) - t*(∫ s in (0 : ℝ)..1, f s)) = 0 := by
  let A := ∫ s in (0 : ℝ)..1, f s
  let F (t : ℝ) := (∫ s in (0 : ℝ)..t, f s) - t*A
  have hAnti (t : ℝ) : F (1-t) = -F t := by
    have hR := intervalIntegral.integral_comp_sub_left (a := t) (b := 1) f 1
    simp only [hsym,sub_self] at hR
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t 1)
    change _ + _ = A at hAdd
    change _ - (1-t)*A = -(_-t*A)
    rw [← hR]
    linarith
  have hI := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) F 1
  simp only [hAnti,intervalIntegral.integral_neg,sub_self,sub_zero] at hI
  change (∫ t in (0 : ℝ)..1, F t) = 0
  linarith

/-- The selected branch's time reflection makes this normalized
primitive the centered primitive used by the gauge. -/
theorem rootPrimitive_mean_zero (δ L u : ℝ) :
    (∫ t in (0 : ℝ)..1, rootPrimitive δ L u t) = 0 := by
  apply integral_reflection_primitive_mean_zero (f := rootImag δ L u)
  · unfold rootImag rootRadicand timeCos
    fun_prop
  · intro t
    have hs : timeCos (1-t) = timeCos t := by
      unfold timeCos
      rw [mul_sub,mul_one,Real.cos_sub]
      simp
    simp only [rootImag,rootRadicand,hs]

theorem rootPrimitive_periodic (δ L u : ℝ) :
    Function.Periodic (rootPrimitive δ L u) 1 := by
  let f := rootImag δ L u
  have hf : Continuous f := by unfold f rootImag rootRadicand timeCos; fun_prop
  have hper (t : ℝ) : f (t+1) = f t := by
    unfold f rootImag rootRadicand timeCos
    rw [mul_add,mul_one,Real.cos_add_two_pi]
  intro t
  have hShift := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t) f 1
  simp only [hper,zero_add] at hShift
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 (t+1))
  change ((∫ s in (0 : ℝ)..t+1, f s) - (t+1)*(∫ s in (0 : ℝ)..1, f s)) =
    (∫ s in (0 : ℝ)..t, f s) - t*(∫ s in (0 : ℝ)..1, f s)
  rw [← hAdd,← hShift]
  ring

private def rootMomentumDelta (δ L u t : ℝ) : ℝ :=
  let s := rootImag δ L u t
  (timeCos t*u*s - (1+δ*timeCos t)*u*(timeCos t*u^2/(2*s)))/s^2

private theorem hasDerivAt_rootMomentum_delta {δ L u t : ℝ}
    (h : 0 < rootRadicand δ L u t) :
    HasDerivAt (fun δ => rootMomentumDerivative δ L u t) (rootMomentumDelta δ L u t) δ := by
  have hr : HasDerivAt (fun z => rootRadicand z L u t) (timeCos t*u^2) δ := by
    unfold rootRadicand
    simpa only [id_eq,one_mul] using ((((hasDerivAt_id δ).mul_const (timeCos t)).const_add 1)
      |>.mul_const (u^2)).sub_const (L^2)
  have hn : HasDerivAt (fun z => (1+z*timeCos t)*u) (timeCos t*u) δ := by
    simpa only [id_eq,one_mul] using
      (((hasDerivAt_id δ).mul_const (timeCos t)).const_add 1).mul_const u
  exact hn.div (hr.sqrt h.ne') (Real.sqrt_pos.mpr h).ne'

private theorem integral_timeCos (t : ℝ) :
    (∫ s in (0 : ℝ)..t, timeCos s) = Real.sin (2*Real.pi*t)/(2*Real.pi) := by
  let C := 2*Real.pi
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have hD (s : ℝ) : HasDerivAt (fun z => Real.sin (C*z)/C) (timeCos s) s := by
    have h := ((Real.hasDerivAt_sin (C*s)).comp s ((hasDerivAt_id s).const_mul C)).div_const C
    simpa only [Function.comp_def,id_eq,mul_one,mul_div_cancel_right₀ _ hC,timeCos,C] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)]
  · simp [C]
  · unfold timeCos
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- The time primitive has the claimed first variation since the mean
of the first harmonic vanishes exactly. -/
theorem hasDerivAt_rootMomentumPrimitive_zero {L u : ℝ} (h : 0 < u^2-L^2) (t : ℝ) :
    HasDerivAt (fun δ => rootMomentumPrimitive δ L u t)
      (rootVariationAmplitude L u * (Real.sin (2*Real.pi*t)/(2*Real.pi))) 0 := by
  let S := {δ : ℝ | 0 < (1-|δ|)*u^2-L^2}
  have hS : IsOpen S := isOpen_lt continuous_const (by fun_prop)
  have h0 : (0 : ℝ) ∈ S := by simpa [S] using h
  have hs : Continuous (fun p : ℝ × ℝ => rootImag p.1 L u p.2) := by
    unfold rootImag rootRadicand timeCos
    fun_prop
  have hsN (p : ℝ × ℝ) (hp : p ∈ S ×ˢ (univ : Set ℝ)) :
      rootImag p.1 L u p.2 ≠ 0 := (Real.sqrt_pos.mpr (rootRadicand_pos_of_margin hp.1 p.2)).ne'
  have hF : ContinuousOn (fun p : ℝ × ℝ => rootMomentumDerivative p.1 L u p.2) (S ×ˢ univ) := by
    unfold rootMomentumDerivative timeCos
    exact ContinuousOn.div (by fun_prop) hs.continuousOn hsN
  have hF' : ContinuousOn (fun p : ℝ × ℝ => rootMomentumDelta p.1 L u p.2) (S ×ˢ univ) := by
    unfold rootMomentumDelta timeCos
    dsimp only
    apply ContinuousOn.div
    · apply ContinuousOn.sub (by fun_prop)
      apply ContinuousOn.mul (by fun_prop)
      exact ContinuousOn.div (by fun_prop) (hs.continuousOn.const_mul _)
        (fun p hp => mul_ne_zero (by norm_num) (hsN p hp))
    · exact hs.continuousOn.pow 2
    · exact fun p hp => pow_ne_zero _ (hsN p hp)
  have hI := hasDerivAt_interval_of_continuous_partials hS h0
    (fun δ => rootMomentumDerivative δ L u) (fun δ => rootMomentumDelta δ L u) hF hF'
    (fun δ hδ s => hasDerivAt_rootMomentum_delta (rootRadicand_pos_of_margin hδ s)) 0
  have hD := (hI t).sub ((hI 1).const_mul t)
  have hDelta (s : ℝ) : rootMomentumDelta 0 L u s = timeCos s*rootVariationAmplitude L u :=
    (hasDerivAt_rootMomentum_delta (rootRadicand_pos_of_margin h0 s)).unique
      (hasDerivAt_rootMomentumDerivative_zero h s)
  simp_rw [hDelta,mul_comm (timeCos _) (rootVariationAmplitude L u),
    intervalIntegral.integral_const_mul,integral_timeCos,mul_one,Real.sin_two_pi,
    zero_div,mul_zero,sub_zero] at hD
  exact hD

private theorem rootMomentumPrimitive_zero (L u t : ℝ) : rootMomentumPrimitive 0 L u t = 0 := by
  simp [rootMomentumPrimitive,rootMomentumDerivative,rootImag,rootRadicand,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem eventually_large_rootMomentumPrimitive {L u τ : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≠ L) (hu : u^2 = L^2+τ^2) :
    ∃ c > 0, ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun u => rootPrimitive δ L u (1/4)) (rootMomentumPrimitive δ L u (1/4)) u ∧
      c * |δ| ≤ |rootMomentumPrimitive δ L u (1/4)| := by
  let B := rootVariationAmplitude L u / (2*Real.pi)
  have hB : B ≠ 0 := div_ne_zero (rootVariationAmplitude_ne_zero hL hτ hτL hu) (by positivity)
  have hpos : 0 < u^2-L^2 := by nlinarith only [hu,sq_pos_of_pos hτ]
  have hquarter : 2*Real.pi*(1/4) = Real.pi/2 := by ring
  have hD : HasDerivAt (fun δ => rootMomentumPrimitive δ L u (1/4)) B 0 := by
    simpa only [B,hquarter,Real.sin_pi_div_two,mul_one_div] using
      hasDerivAt_rootMomentumPrimitive_zero hpos (1/4)
  let c := |B|/2
  have hc : 0 < c := half_pos (abs_pos.mpr hB)
  have hcB : c < |B| := half_lt_self (abs_pos.mpr hB)
  have hlt := hD.tendsto_slope_zero.abs.eventually (lt_mem_nhds hcB)
  have hmarg : ∀ᶠ δ : ℝ in 𝓝[≠] 0, 0 < (1-|δ|)*u^2-L^2 := by
    have hOpen : IsOpen {δ : ℝ | 0 < (1-|δ|)*u^2-L^2} := isOpen_lt continuous_const (by fun_prop)
    have hmem : (0 : ℝ) ∈ {δ : ℝ | 0 < (1-|δ|)*u^2-L^2} := by simpa using hpos
    have hev : ∀ᶠ δ : ℝ in 𝓝 0, 0 < (1-|δ|)*u^2-L^2 := hOpen.mem_nhds hmem
    exact hev.filter_mono nhdsWithin_le_nhds
  refine ⟨c,hc,?_⟩
  filter_upwards [hlt,hmarg, self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with δ hδ hm hn
  refine ⟨hasDerivAt_rootPrimitive_momentum hm (1/4),?_⟩
  have hn' : δ ≠ 0 := hn
  simp only [zero_add,rootMomentumPrimitive_zero,sub_zero,smul_eq_mul,abs_mul,abs_inv] at hδ
  exact (lt_div_iff₀ (abs_pos.mpr hn')).mp (by rwa [div_eq_inv_mul] : c < |rootMomentumPrimitive δ L u (1/4)| / |δ|) |>.le

/-- In the cosine example one of the two real Fourier hops has an
exponential gain with the stated physical (N|delta|) scale. -/
theorem eventually_cosineHop_amplification {L u τ : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≠ L) (hu : u^2 = L^2+τ^2) :
    ∃ c > 0, ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ M d N : ℝ, 0 < M → 0 < d → 0 < N →
      let ψ := fun h : ℝ => Complex.I * (rootPrimitive δ L (u+h*(2*Real.pi*d*N)) (1/4) : ℂ)
      ∀ᶠ h in 𝓝[>] (0 : ℝ), Real.exp (c*(M*d) * |δ| * N) ≤
        max ‖timeGauge M h (ψ 0) / timeGauge M h (ψ h)‖
          ‖timeGauge M h (ψ 0) / timeGauge M h (ψ (-h))‖ := by
  obtain ⟨c,hc,hδ⟩ := eventually_large_rootMomentumPrimitive hL hτ hτL hu
  refine ⟨Real.pi*c,mul_pos Real.pi_pos hc,?_⟩
  filter_upwards [hδ,self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with δ hδ hn
  intro M d N hM hd hN
  let A := 2*Real.pi*d*N
  let B := rootMomentumPrimitive δ L u (1/4)
  have hA : 0 < A := by dsimp [A]; positivity
  have hshift : HasDerivAt (fun h : ℝ => u+h*A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const A).const_add u
  have hR : HasDerivAt (fun h : ℝ => rootPrimitive δ L (u+h*A) (1/4)) (B*A) 0 := by
    exact hδ.1.comp_of_eq 0 hshift (by simp)
  have hψ : HasDerivAt (fun h : ℝ => Complex.I*(rootPrimitive δ L (u+h*A) (1/4) : ℂ))
      (Complex.I*(B*A : ℝ)) 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hR).const_mul Complex.I
  apply eventually_oneHop_amplification M hψ
  simp only [Complex.mul_im,Complex.I_re,Complex.ofReal_im,Complex.I_im,Complex.ofReal_re,
    zero_mul,one_mul,zero_add,abs_mul,abs_of_pos hM,abs_of_pos hA]
  have hn' : δ ≠ 0 := hn
  have hsmall : 0 < Real.pi*c*(M*d) * |δ| * N := by positivity
  have hfac := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ.2 hM.le) hA.le
  have heq : M*(c * |δ|)*A = 2*(Real.pi*c*(M*d) * |δ| * N) := by dsimp [A]; ring
  rw [heq] at hfac
  linarith only [hfac,hsmall]

/-- A complex-analytic real-valued function on a connected open collar
is constant. This covers a complex time coordinate as well. -/
theorem analytic_constant_of_im_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (him : ∀ z ∈ U, (f z).im = 0) :
    ∃ c : ℝ, ∀ z ∈ U, f z = (c : ℂ) := by
  by_cases hne : U.Nonempty
  · obtain ⟨z,hz⟩ := hne
    rcases hf.is_constant_or_isOpen hconn with hconst | hopen
    · obtain ⟨c,hc⟩ := hconst
      have hi : c.im = 0 := hc z hz ▸ him z hz
      refine ⟨c.re,fun w hw => (hc w hw).trans ?_⟩
      apply Complex.ext <;> simp [hi]
    · obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hopen U Subset.rfl hU) (f z) ⟨z,hz,rfl⟩
      let w := f z+((ε/2 : ℝ) : ℂ)*Complex.I
      have hw : w ∈ Metric.ball (f z) ε := by
        rw [Metric.mem_ball,dist_eq_norm]
        simp only [w,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]
        linarith
      obtain ⟨v,hv,hvw⟩ := hball hw
      have he := congrArg Complex.im hvw
      simp only [w,him v hv,Complex.add_im,him z hz,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] at he
      exact False.elim (by linarith)
  · exact ⟨0,fun z hz => False.elim (hne ⟨z,hz⟩)⟩

/-- Euler's identity on a one-dimensional analytic branch forces a
linear function, including branches meeting the origin. -/
theorem homogeneous_oneVariable_linear {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (heuler : ∀ z ∈ U, z*deriv f z = f z) :
    ∃ c : ℂ, ∀ z ∈ U, f z = c*z := by
  by_cases hne : ∃ z ∈ U, z ≠ 0
  · obtain ⟨z,hz,hz0⟩ := hne
    obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp
      (hU.inter (isClosed_singleton (x := (0 : ℂ))).isOpen_compl) z ⟨hz,hz0⟩
    let g := fun w => f w/w
    have hgD (w : ℂ) (hw : w ∈ Metric.ball z r) : HasDerivAt g 0 w := by
      have hmem := hrU hw
      have hw0 : w ≠ 0 := hmem.2
      have hd := (hf w hmem.1).differentiableAt.hasDerivAt.div (hasDerivAt_id w) hw0
      convert hd using 1 <;> try rfl
      simp only [id_eq,mul_one,mul_comm (deriv f w),heuler w hmem.1,sub_self,zero_div]
    obtain ⟨c,hc⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball z r).isPreconnected (fun w hw => (hgD w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hgD w hw).deriv)
    refine ⟨c,hf.eqOn_of_preconnected_of_eventuallyEq (fun w _ => analyticAt_const.mul analyticAt_id)
      hconn hz ?_⟩
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    exact (div_eq_iff (show w ≠ 0 from (hrU hw).2)).mp (hc w hw)
  · push Not at hne
    refine ⟨0,fun z hz => ?_⟩
    rw [hne z hz]
    simpa only [zero_mul] using (heuler 0 (hne z hz ▸ hz)).symm

/-- In adapted two-angle coordinates, a real derivative in the fast
direction and degree-one homogeneity force a linear time gauge phase
on the whole protected branch. -/
theorem homogeneous_twoAngles_linear_of_real_fastDerivative
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hconn : IsPreconnected U)
    {ψ : ℂ × ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ U)
    (heuler : ∀ z ∈ U, fderiv ℂ ψ z z = ψ z)
    (hreal : ∀ z ∈ U, (fderiv ℂ ψ z (1,0)).im = 0) :
    ∃ c : ℝ, ∃ b : ℂ, ∀ z ∈ U, ψ z = (c : ℂ)*z.1+b*z.2 := by
  by_cases hne : U.Nonempty
  · obtain ⟨p,hp⟩ := hne
    have hPartial : AnalyticOnNhd ℂ (fun z => fderiv ℂ ψ z (1,0)) U := by
      intro z hz
      let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1,0)
      change AnalyticAt ℂ (ev ∘ fderiv ℂ ψ) z
      exact (ev.analyticAt _).comp (hψ z hz).fderiv
    obtain ⟨c,hc⟩ := analytic_constant_of_im_eq_zero hU hconn hPartial hreal
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU p hp
    let U₁ := Metric.ball p.1 r
    let U₂ := Metric.ball p.2 r
    have hprod {x y : ℂ} (hx : x ∈ U₁) (hy : y ∈ U₂) : (x,y) ∈ U := by
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hx,hy⟩
    have hp₁ : p.1 ∈ U₁ := Metric.mem_ball_self hr
    let g := fun y : ℂ => ψ (p.1,y)-(c : ℂ)*p.1
    have hgD (y : ℂ) (hy : y ∈ U₂) : HasDerivAt g (fderiv ℂ ψ (p.1,y) (0,1)) y := by
      have hy' := (hψ _ (hprod hp₁ hy)).differentiableAt.hasFDerivAt
      exact (hy'.comp_hasDerivAt y ((hasDerivAt_const y p.1).prodMk (hasDerivAt_id y))).sub_const _
    have hgA : AnalyticOnNhd ℂ g U₂ :=
      DifferentiableOn.analyticOnNhd
        (fun y hy => (hgD y hy).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
    have hEg (y : ℂ) (hy : y ∈ U₂) : y*deriv g y = g y := by
      have hEq := heuler (p.1,y) (hprod hp₁ hy)
      have hsplit : (p.1,y) = p.1 • ((1,0) : ℂ × ℂ) + y • ((0,1) : ℂ × ℂ) := by
        ext <;> simp [smul_eq_mul]
      conv at hEq => lhs; arg 2; rw [hsplit]
      rw [map_add,map_smul,map_smul,hc _ (hprod hp₁ hy)] at hEq
      rw [(hgD y hy).deriv]
      dsimp only [g]
      change p.1*(c : ℂ)+y*fderiv ℂ ψ (p.1,y) (0,1) = ψ (p.1,y) at hEq
      linear_combination hEq
    obtain ⟨b,hb⟩ := homogeneous_oneVariable_linear Metric.isOpen_ball
      (convex_ball p.2 r).isPreconnected hgA hEg
    have hFirst (x y : ℂ) (hx : x ∈ U₁) (hy : y ∈ U₂) :
        ψ (x,y)-(c : ℂ)*x = g y := by
      let f := fun w : ℂ => ψ (w,y)-(c : ℂ)*w
      have hfD (w : ℂ) (hw : w ∈ U₁) : HasDerivAt f 0 w := by
        have hh := (hψ _ (hprod hw hy)).differentiableAt.hasFDerivAt
        have hψw : HasDerivAt (fun w : ℂ => ψ (w,y)) (c : ℂ) w := by
          simpa only [Function.comp_def,id_eq,hc _ (hprod hw hy)] using
            hh.comp_hasDerivAt w ((hasDerivAt_id w).prodMk (hasDerivAt_const w y))
        have hl : HasDerivAt (fun w : ℂ => (c : ℂ)*w) (c : ℂ) w := by
          simpa only [id_eq,mul_one] using (hasDerivAt_id w).const_mul (c : ℂ)
        change HasDerivAt ((fun w : ℂ => ψ (w,y)) - fun w => (c : ℂ)*w) 0 w
        rw [← sub_self (c : ℂ)]
        exact hψw.sub hl
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball p.1 r).isPreconnected
        (fun w hw => (hfD w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hfD w hw).deriv) hx hp₁
    refine ⟨c,b,hψ.eqOn_of_preconnected_of_eventuallyEq (fun z _ => ?_) hconn hp ?_⟩
    · exact (analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z)).add
        (analyticAt_const.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z))
    · filter_upwards [Metric.ball_mem_nhds p hr] with z hz
      have hz' : z ∈ U₁ ×ˢ U₂ := by
        rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hz
        exact hz
      have h := hFirst z.1 z.2 hz'.1 hz'.2
      rw [hb _ hz'.2] at h
      have he : (z.1,z.2) = z := Prod.mk.eta
      rw [he] at h
      linear_combination h
  · exact ⟨0,0,fun z hz => False.elim (hne ⟨z,hz⟩)⟩

end PeriodicAcoustic.R091
