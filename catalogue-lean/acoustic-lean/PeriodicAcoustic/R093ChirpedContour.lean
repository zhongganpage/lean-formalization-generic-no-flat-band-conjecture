import PeriodicAcoustic.Class70StripFourierContour
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Contour bounds for a rapid mode kept in the original longitude. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace PeriodicAcoustic.R093

def vertical (x s : ℝ) : ℂ := (x : ℂ)+(s : ℂ)*Complex.I

@[simp] theorem vertical_im (x s : ℝ) : (vertical x s).im = s := by
  simp [vertical,Complex.add_im,Complex.mul_im]

private theorem abs_le_verticalSegment {s t : ℝ} (ht : t ∈ uIcc 0 s) : |t| ≤ |s| := by
  rcases le_total 0 s with hs | hs
  · rw [uIcc_of_le hs] at ht
    simpa [abs_of_nonneg ht.1,abs_of_nonneg hs] using ht.2
  · rw [uIcc_of_ge hs] at ht
    simpa [abs_of_nonpos ht.2,abs_of_nonpos hs] using neg_le_neg ht.1

theorem vertical_im_integral (z : ℂ → ℂ) {w : ℝ} (x s : ℝ) (hs : |s| < w)
    (hz : AnalyticOnNhd ℂ z {Z | |Z.im| < w}) :
    (z (vertical x s)).im-(z (x : ℂ)).im =
      ∫ t in (0 : ℝ)..s, (deriv z (vertical x t)).re := by
  have hpath (t : ℝ) : HasDerivAt (vertical x) Complex.I t := by
    have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa only [id_eq,Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
    change HasDerivAt (fun y : ℝ => (x : ℂ)+(y : ℂ)*Complex.I) Complex.I t
    simpa only [one_mul] using (hi.mul_const Complex.I).const_add (x : ℂ)
  have hMap : MapsTo (vertical x) (uIcc 0 s) {Z | |Z.im| < w} := by
    intro t ht
    exact (by simpa using (abs_le_verticalSegment ht).trans_lt hs)
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 s) :
      HasDerivAt (fun t => (z (vertical x t)).im) (deriv z (vertical x t)).re t := by
    have hZ := (hz _ (hMap ht)).differentiableAt.hasDerivAt
    have h := (hZ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hpath t)
    have hi := (Complex.imCLM.hasFDerivAt (x := z (vertical x t))).comp_hasDerivAt t h
    simpa [Complex.mul_im,smul_eq_mul,Function.comp_def] using hi
  have hcon : ContinuousOn (fun t => (deriv z (vertical x t)).re) (uIcc 0 s) := by
    apply Complex.continuous_re.comp_continuousOn
    exact (hz.deriv.continuousOn).comp (fun t _ => (hpath t).continuousAt.continuousWithinAt) hMap
  simpa [vertical] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcon.intervalIntegrable).symm

theorem vertical_im_lower (z : ℂ → ℂ) {w c : ℝ} (x s : ℝ) (hs : |s| < w)
    (hz : AnalyticOnNhd ℂ z {Z | |Z.im| < w}) (hreal : (z (x : ℂ)).im = 0)
    (hD : ∀ Z : ℂ, |Z.im| < w → c ≤ (deriv z Z).re) :
    (0 ≤ s → c*s ≤ (z (vertical x s)).im) ∧
    (s ≤ 0 → (z (vertical x s)).im ≤ c*s) := by
  have h := vertical_im_integral z x s hs hz
  rw [hreal,sub_zero] at h
  have hb (t : ℝ) (ht : t ∈ uIcc 0 s) : c ≤ (deriv z (vertical x t)).re :=
    hD _ (by simpa using (abs_le_verticalSegment ht).trans_lt hs)
  have hi : IntervalIntegrable (fun t => (deriv z (vertical x t)).re) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    exact Complex.continuous_re.comp_continuousOn (hz.deriv.continuousOn.comp
      (by unfold vertical; fun_prop) (fun t ht => by
        exact (by simpa using (abs_le_verticalSegment ht).trans_lt hs)))
  constructor
  · intro hs0
    rw [h]
    have hl := intervalIntegral.integral_mono_on hs0 intervalIntegrable_const hi
      (fun t ht => hb t (by simpa only [uIcc_of_le hs0] using ht))
    simpa [mul_comm] using hl
  · intro hs0
    rw [h,intervalIntegral.integral_symm]
    have hl := intervalIntegral.integral_mono_on hs0 intervalIntegrable_const hi.symm
      (fun t ht => hb t (by simpa only [uIcc_of_ge hs0] using ht))
    simp at hl
    linarith

theorem vertical_im_abs_upper (z : ℂ → ℂ) {w C : ℝ} (x s : ℝ) (hs : |s| < w)
    (hz : AnalyticOnNhd ℂ z {Z | |Z.im| < w}) (hreal : (z (x : ℂ)).im = 0)
    (hD : ∀ Z : ℂ, |Z.im| < w → |(deriv z Z).re| ≤ C) :
    |(z (vertical x s)).im| ≤ C*|s| := by
  have h := vertical_im_integral z x s hs hz
  rw [hreal,sub_zero] at h
  rw [h,← Real.norm_eq_abs]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (f := fun t => (deriv z (vertical x t)).re) (a := (0 : ℝ)) (b := s) (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hD _ (by simpa using (abs_le_verticalSegment (uIoc_subset_uIcc ht)).trans_lt hs))

def rapidMode (A z : ℂ → ℂ) (k N : ℤ) (Z : ℂ) : ℂ :=
  A Z*Complex.exp (((k*N : ℤ) : ℂ)*(2*Real.pi*Complex.I)*z Z)

private theorem norm_rapidKernel (k N g : ℤ) (z : ℂ → ℂ) (Z : ℂ) :
    ‖Complex.exp (((k*N : ℤ) : ℂ)*(2*Real.pi*Complex.I)*z Z)*
      Complex.exp (-(g : ℂ)*(2*Real.pi*Complex.I)*Z)‖ =
    Real.exp (2*Real.pi*((g : ℝ)*Z.im-(k : ℝ)*(N : ℝ)*(z Z).im)) := by
  rw [← Complex.exp_add,Complex.norm_exp]
  congr 1
  simp only [Int.cast_mul,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.intCast_re,
    Complex.intCast_im,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im]
  ring

/-- A single nonzero physical rapid label is exponentially small at
low prepared frequencies, on the one-sided contour appropriate to its sign. -/
theorem norm_rapidMode_lowFourier (A z : ℂ → ℂ) {w c C σ Q : ℝ}
    {k N g : ℤ} (hσ : 0 < σ) (hQ : 0 < Q) (hs : σ/Q < w) (hN : 0 ≤ N)
    (hLow : |(g : ℝ)| ≤ c*|(k : ℝ)| * (N : ℝ)/2)
    (hz : AnalyticOnNhd ℂ z {Z | |Z.im| < w}) (hA : AnalyticOnNhd ℂ A {Z | |Z.im| < w})
    (hReal : ∀ x : ℝ, (z (x : ℂ)).im = 0)
    (hDeck : ∀ Z : ℂ, |Z.im| < w → z (Z+1) = z Z+1)
    (hPeriodic : ∀ Z : ℂ, |Z.im| < w → A (Z+1) = A Z)
    (hD : ∀ Z : ℂ, |Z.im| < w → c ≤ (deriv z Z).re)
    (hA_bound : ∀ Z : ℂ, |Z.im| ≤ σ/Q → ‖A Z‖ ≤ C) :
    ‖Class70.stripFourierIntegral (rapidMode A z k N) g‖ ≤
      C*Real.exp (-(Real.pi*c*σ)*|(k : ℝ)| * (N : ℝ)/Q) := by
  let r := σ/Q
  have hr : 0 ≤ r := (div_pos hσ hQ).le
  let s := if 0 ≤ k then r else -r
  have hAbs : |s| = r := by by_cases h : 0 ≤ k <;> simp [s,h,abs_of_nonneg hr]
  have hs' : |s| < w := hAbs.trans_lt hs
  let K : ℂ := ((k*N : ℤ) : ℂ)*(2*Real.pi*Complex.I)
  let G : ℂ := -(g : ℂ)*(2*Real.pi*Complex.I)
  let integrand (Z : ℂ) := A Z*Complex.exp (K*z Z)*Complex.exp (G*Z)
  have hInt : DifferentiableOn ℂ integrand {Z | |Z.im| < w} := by
    intro Z hZ
    have gz := (hz Z hZ).differentiableAt
    have ga := (hA Z hZ).differentiableAt
    exact (show DifferentiableAt ℂ integrand Z by unfold integrand; fun_prop).differentiableWithinAt
  have hK : Complex.exp K = 1 := Complex.exp_int_mul_two_pi_mul_I (k*N)
  have hG : Complex.exp G = 1 := by simpa [G] using Complex.exp_int_mul_two_pi_mul_I (-g)
  have hIntPeriod (Z : ℂ) (hZ : |Z.im| < w) : integrand (Z+1) = integrand Z := by
    simp [integrand,hDeck Z hZ,hPeriodic Z hZ,mul_add,Complex.exp_add,hK,hG]
  change ‖∫ x : ℝ in 0..1, integrand (x : ℂ)‖ ≤ _
  rw [Class70.periodicStrip_intervalIntegral_eq_shift integrand w s hs' hInt hIntPeriod]
  have hPoint (x : ℝ) : ‖integrand (vertical x s)‖ ≤
      C*Real.exp (-(Real.pi*c*σ)*|(k : ℝ)| * (N : ℝ)/Q) := by
    have hzLower := vertical_im_lower z x s hs' hz (hReal x) hD
    have hKg : c*|(k : ℝ)| * r ≤ (k : ℝ)*(z (vertical x s)).im := by
      by_cases hk : 0 ≤ k
      · have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
        rw [abs_of_nonneg hk']
        have hh := hzLower.1 (by simpa [s,hk] using hr)
        have hsim : c*r ≤ (z (vertical x s)).im := by simpa [s,hk] using hh
        calc
          c*(k : ℝ)*r = (k : ℝ)*(c*r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsim hk'
      · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
        rw [abs_of_nonpos hk']
        calc
          c*(-(k : ℝ))*r = (k : ℝ)*(c*(-r)) := by ring
          _ ≤ _ := mul_le_mul_of_nonpos_left (by
            simpa [s,hk] using hzLower.2 (by simpa [s,hk] using neg_nonpos.mpr hr)) hk'
    have hN' : 0 ≤ (N : ℝ) := by exact_mod_cast hN
    have hUpper := mul_le_mul_of_nonneg_right hLow hr
    have hgUpper : (g : ℝ)*s ≤ |(g : ℝ)| * r := by
      simpa only [abs_mul,hAbs] using le_abs_self ((g : ℝ)*s)
    have hkLower := mul_le_mul_of_nonneg_right hKg hN'
    have hexp : 2*Real.pi*((g : ℝ)*s-(k : ℝ)*(N : ℝ)*(z (vertical x s)).im) ≤
        -(Real.pi*c*σ)*|(k : ℝ)| * (N : ℝ)/Q := by
      have hexp' : (g : ℝ)*s-(k : ℝ)*(N : ℝ)*(z (vertical x s)).im ≤
          -(c*|(k : ℝ)| * (N : ℝ)*r/2) := by linarith only [hUpper,hgUpper,hkLower]
      refine (mul_le_mul_of_nonneg_left hexp' (by positivity)).trans_eq ?_
      unfold r
      ring
    change ‖A (vertical x s)*Complex.exp (K*z (vertical x s))*Complex.exp (G*vertical x s)‖ ≤ _
    rw [mul_assoc,norm_mul,norm_rapidKernel,vertical_im]
    have hAb := hA_bound (vertical x s) (by rw [vertical_im,hAbs])
    exact mul_le_mul hAb (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) ((norm_nonneg _).trans hAb)
  simpa only [vertical,sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (fun x _ => hPoint x)

/-- The marking has exactly the medium derivative on the real line. -/
theorem preparedLongitude_deriv (F m : ℝ → ℝ) {Q : ℝ} (hQ : Q ≠ 0) (x : ℝ)
    (hF : HasDerivAt F (m (Q*x)-1) (Q*x)) :
    HasDerivAt (fun x => x+F (Q*x)/Q) (m (Q*x)) x := by
  have hScale : HasDerivAt (fun x => Q*x) Q x := by simpa using (hasDerivAt_id x).const_mul Q
  have hf := (hF.comp x hScale).div_const Q
  have h := (hasDerivAt_id x).add hf
  convert h using 1 <;> first | rfl | (field_simp [hQ]; ring)

def unshiftedRapidArgument (F : ℂ → ℂ) (Q N : ℝ) (nativePoint preparedRapid : ℂ) : ℂ :=
  preparedRapid-((N/Q : ℝ) : ℂ)*F ((Q : ℂ)*nativePoint)

theorem unshiftedRapidArgument_graph (F : ℂ → ℂ) {Q : ℝ} (hQ : Q ≠ 0)
    (N : ℝ) (z : ℂ) :
    unshiftedRapidArgument F Q N z ((N : ℂ)*(z+F ((Q : ℂ)*z)/(Q : ℂ))) = (N : ℂ)*z := by
  unfold unshiftedRapidArgument
  rw [Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hQ]
  ring

/-- The independent prepared rapid angle may be held real even when
the intermediate angle is complex, producing exact exponential growth. -/
theorem unshiftedUnitMode_norm (F : ℂ → ℂ) (Q N v : ℝ) (z : ℂ) :
    ‖Complex.exp (2*(Real.pi : ℂ)*Complex.I*unshiftedRapidArgument F Q N z (v : ℂ))‖ =
      Real.exp (2*Real.pi*(F ((Q : ℂ)*z)).im*(N/Q)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [unshiftedRapidArgument,Complex.mul_re,Complex.mul_im,Complex.sub_im]
  ring

theorem cosineMark_im (a b : ℝ) :
    (((a : ℂ)/(2*(Real.pi : ℂ)))*Complex.sin (2*(Real.pi : ℂ)*((b : ℂ)*Complex.I))).im =
      a/(2*Real.pi)*Real.sinh (2*Real.pi*b) := by
  rw [← mul_assoc,Complex.sin_mul_I]
  have h1 : (a : ℂ)/(2*(Real.pi : ℂ)) = ((a/(2*Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  have h2 : 2*(Real.pi : ℂ)*(b : ℂ) = ((2*Real.pi*b : ℝ) : ℂ) := by push_cast; rfl
  rw [h1,h2,← Complex.ofReal_sinh]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    Complex.I_re,mul_one,mul_zero,sub_zero,add_zero]

/-- In the `1/N` prepared strip, all three original widths stay bounded
uniformly as long as the intermediate carrier is at most the rapid one. -/
theorem originalWidths_of_narrowStrip (z : ℂ → ℂ) {w Q N t C : ℝ}
    (hQ : 0 ≤ Q) (hQN : Q ≤ N) (hN : 1 ≤ N) (hC : 0 ≤ C) (x s : ℝ)
    (hs : |s| < w) (hThin : |s| ≤ t/N)
    (hz : AnalyticOnNhd ℂ z {Z | |Z.im| < w}) (hReal : (z (x : ℂ)).im = 0)
    (hD : ∀ Z : ℂ, |Z.im| < w → |(deriv z Z).re| ≤ C) :
    let v := (z (vertical x s)).im
    |v| ≤ C*t ∧ |Q*v| ≤ C*t ∧ |N*v| ≤ C*t := by
  dsimp only
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have h := vertical_im_abs_upper z x s hs hz hReal hD
  have hb := h.trans (mul_le_mul_of_nonneg_left hThin hC)
  have hFull : N*|(z (vertical x s)).im| ≤ C*t := by
    refine (mul_le_mul_of_nonneg_left hb hN'.le).trans_eq ?_
    field_simp [hN'.ne']
  rw [abs_mul,abs_mul,abs_of_nonneg hQ,abs_of_nonneg hN'.le]
  exact ⟨(le_mul_of_one_le_left (abs_nonneg _) hN).trans hFull,
    (mul_le_mul_of_nonneg_right hQN (abs_nonneg _)).trans hFull,hFull⟩

/-- A bounded native layer stays bounded on the prepared thin strip. -/
theorem norm_preparedNativeLayer_of_thinStrip {B : Type*} [Norm B]
    (f : ℂ → ℂ → ℂ → B) (z : ℂ → ℂ) {w Q N t C L : ℝ}
    (hQ : 0 ≤ Q) (hQN : Q ≤ N) (hN : 1 ≤ N) (hC : 0 ≤ C) (x s : ℝ)
    (hs : |s| < w) (hThin : |s| ≤ t/N)
    (hz : AnalyticOnNhd ℂ z {Z | |Z.im| < w}) (hReal : (z (x : ℂ)).im = 0)
    (hD : ∀ Z : ℂ, |Z.im| < w → |(deriv z Z).re| ≤ C)
    (hBound : ∀ u v a : ℂ, |u.im| ≤ C*t → |v.im| ≤ C*t → |a.im| ≤ C*t →
      ‖f u v a‖ ≤ L) :
    let u := z (vertical x s)
    ‖f u ((Q : ℂ)*u) ((N : ℂ)*u)‖ ≤ L := by
  obtain ⟨h0,h1,h2⟩ := originalWidths_of_narrowStrip z hQ hQN hN hC x s hs hThin hz hReal hD
  refine hBound _ _ _ h0 ?_ ?_
  · simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using h1
  · simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using h2

section VectorFourier

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

def horizontalFourierCoefficient (f : ℂ → B) (s : ℝ) (n : ℤ) : B :=
  ∫ x in (0 : ℝ)..1, Complex.exp (-(n : ℂ)*(2*Real.pi*Complex.I)*(x : ℂ)) • f (vertical x s)

/-- Horizontal translates give exactly the signed Fourier multipliers,
also for operator-valued coefficients. -/
theorem horizontalFourierCoefficient_shift (f : ℂ → B) {w : ℝ} (s : ℝ) (hs : |s| < w)
    (hf : DifferentiableOn ℂ f {z | |z.im| < w})
    (hp : ∀ z : ℂ, |z.im| < w → f (z+1) = f z) (n : ℤ) :
    horizontalFourierCoefficient f s n =
      (Real.exp (-(2*Real.pi*s)*(n : ℝ)) : ℂ) • horizontalFourierCoefficient f 0 n := by
  let c : ℂ := -(n : ℂ)*(2*Real.pi*Complex.I)
  let F (z : ℂ) := Complex.exp (c*z) • f z
  let z₀ : ℂ := ⟨0,0⟩
  let z₁ : ℂ := ⟨1,s⟩
  have hWidth : ∀ z ∈ (uIcc z₀.re z₁.re ×ℂ uIcc z₀.im z₁.im), |z.im| < w :=
    fun _ hz => (abs_le_verticalSegment hz.2).trans_lt hs
  have hD : DifferentiableOn ℂ F (uIcc z₀.re z₁.re ×ℂ uIcc z₀.im z₁.im) := by
    apply DifferentiableOn.smul _ (hf.mono hWidth)
    exact (show Differentiable ℂ (fun z : ℂ => Complex.exp (c*z)) by fun_prop).differentiableOn
  have hC : Complex.exp c = 1 := by simpa [c] using Complex.exp_int_mul_two_pi_mul_I (-n)
  have heq := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z₀ z₁ hD
  have hVert : (∫ t in (0 : ℝ)..s, F (vertical 1 t)) =
      ∫ t in (0 : ℝ)..s, F (vertical 0 t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htW : |(vertical 0 t).im| < w := by simpa using (abs_le_verticalSegment ht).trans_lt hs
    have hv : vertical 1 t = vertical 0 t+1 := by simp [vertical,add_comm]
    change F (vertical 1 t) = F (vertical 0 t)
    rw [hv]
    simp [F,Complex.exp_add,hp _ htW,mul_add,hC]
  have heq' : (∫ x in (0 : ℝ)..1, F (vertical x 0)) =
      ∫ x in (0 : ℝ)..1, F (vertical x s) := by
    change (∫ x in (0 : ℝ)..1, F (vertical x 0)) - (∫ x in (0 : ℝ)..1, F (vertical x s)) +
      Complex.I • (∫ t in (0 : ℝ)..s, F (vertical 1 t)) -
      Complex.I • (∫ t in (0 : ℝ)..s, F (vertical 0 t)) = 0 at heq
    simpa only [hVert,add_sub_cancel_right,sub_eq_zero] using heq
  have hscale : Complex.exp (c*((s : ℂ)*Complex.I)) = (Real.exp ((2*Real.pi*s)*(n : ℝ)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    apply Complex.ext
    · simp [c,Complex.mul_re,Complex.mul_im]
      ring
    · simp [c,Complex.mul_re,Complex.mul_im]
  have hshift (x : ℝ) : F (vertical x s) =
      (Real.exp ((2*Real.pi*s)*(n : ℝ)) : ℂ) •
        (Complex.exp (c*(x : ℂ)) • f (vertical x s)) := by
    unfold F
    rw [vertical,mul_add,add_comm (c*(x : ℂ)),Complex.exp_add,hscale,mul_smul]
  have hzero (x : ℝ) : F (vertical x 0) = Complex.exp (c*(x : ℂ)) • f (vertical x 0) := by
    simp [F,vertical]
  simp_rw [hzero,hshift] at heq'
  rw [intervalIntegral.integral_smul] at heq'
  change horizontalFourierCoefficient f 0 n =
    (Real.exp ((2*Real.pi*s)*(n : ℝ)) : ℂ) • horizontalFourierCoefficient f s n at heq'
  rw [heq',smul_smul,← Complex.ofReal_mul,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,
    Complex.ofReal_one,one_smul]

end VectorFourier

end PeriodicAcoustic.R093
