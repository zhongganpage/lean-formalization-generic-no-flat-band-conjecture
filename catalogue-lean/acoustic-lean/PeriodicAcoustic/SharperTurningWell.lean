import PeriodicAcoustic.Class52PositiveSquares
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The literal sharper axial-floor splitting and the associated
turning-well form bound from catalogue remark R065. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped BigOperators ComplexConjugate Interval

namespace PeriodicAcoustic.R065

open Class49 Class52
attribute [local instance] circleHaarMeasureSpace

abbrev a : ℝ := 1/50
abbrev b : ℝ := 49/760

def layerFloor (x : ℝ) : ℝ := a + b*x^2

theorem weighted_pair_identity (c d : ℝ) (h : c+d ≠ 0) (u v : ℂ) :
    c*Complex.normSq u+d*Complex.normSq v =
      c*d/(c+d)*Complex.normSq (u+v) + Complex.normSq ((c : ℂ)*u-(d : ℂ)*v)/(c+d) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [h]
  ring

private theorem character_normSq (q : Index) (x : Cell) : Complex.normSq (mFourier q x) = 1 := by
  have h : ‖mFourier q x‖ = 1 := by
    simp [mFourier,Fin.prod_univ_three,fourier_apply,Circle.norm_coe]
  rw [Complex.normSq_eq_norm_sq,h,one_pow]

private def firstError (X Z : ℂ) : ℂ := (1/20 : ℂ)*(-Z*(1-X))-(1/40 : ℂ)*(1-X*Z)
private def secondError (T Z : ℂ) : ℂ := (49/100 : ℂ)*(1+T^2*Z)-(1/60 : ℂ)*(T^2*(1-Z))

/-- Two direct square completions leave the literal two other positive
stencils untouched. -/
theorem alpha_eq_layerFloor_plus_squares (x : Cell) :
    let T := mFourier (g 1 0 0) x
    let X := mFourier (g 0 1 0) x
    let Z := mFourier (g 0 0 1) x
    alpha x = layerFloor T.re + Complex.normSq (firstError X Z)/(3/40 : ℝ) +
      Complex.normSq (secondError T Z)/(38/75 : ℝ) +
      (3/40 : ℝ)*Complex.normSq (stencilValue (squareStencil 3) x) +
      (1/20 : ℝ)*Complex.normSq (stencilValue (squareStencil 4) x) := by
  intro T X Z
  have hT : Complex.normSq T = 1 := character_normSq _ _
  have hZ : Complex.normSq Z = 1 := character_normSq _ _
  have hTZ : mFourier (g 2 0 1) x = T^2*Z := by
    have h0 : g 2 0 1 = g 1 0 0+g 1 0 0+g 0 0 1 := by decide +kernel
    simp only [h0,mFourier_add,T,Z,pow_two]
  have hXZ : mFourier (g 0 1 1) x = X*Z := by
    have h0 : g 0 1 1 = g 0 1 0+g 0 0 1 := by decide +kernel
    simp only [h0,mFourier_add,X,Z]
  have hFirst : stencilValue (squareStencil 0) x = 1+T^2*Z := by
    simp [stencilValue,squareStencil,mFourier_zero,hTZ]
  have hSecond : stencilValue (squareStencil 1) x = 1-X := by
    simp [stencilValue,squareStencil,mFourier_zero,X,sub_eq_add_neg]
  have hThird : stencilValue (squareStencil 2) x = 1-X*Z := by
    simp [stencilValue,squareStencil,mFourier_zero,hXZ,sub_eq_add_neg]
  have hnorm : Complex.normSq (-Z*(1-X)) = Complex.normSq (1-X) := by
    rw [map_mul, Complex.normSq_neg, hZ,one_mul]
  have hnT : Complex.normSq (T^2) = 1 := by rw [map_pow,hT,one_pow]
  have hnormT : Complex.normSq (T^2*(1-Z)) = Complex.normSq (1-Z) := by
    rw [map_mul,hnT,one_mul]
  have hsum1 : -Z*(1-X)+(1-X*Z) = 1-Z := by ring
  have hsum2 : 1+T^2*Z+T^2*(1-Z) = 1+T^2 := by ring
  have h1 := weighted_pair_identity (1/20) (1/40) (by norm_num) (-Z*(1-X)) (1-X*Z)
  rw [hnorm,hsum1] at h1
  have h2 := weighted_pair_identity (49/100) (1/60) (by norm_num) (1+T^2*Z) (T^2*(1-Z))
  rw [hnormT,hsum2] at h2
  have hcos : Complex.normSq (1+T^2) = 4*T.re^2 := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      zero_add,pow_two,Complex.mul_re,Complex.mul_im] at hT ⊢
    nlinarith only [hT,congrArg (fun w : ℝ => w^2) hT]
  rw [alpha_eq_positive_stencil_squares,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  change a + ((98:ℝ)/200*Complex.normSq (stencilValue (squareStencil 0) x) +
    ((10:ℝ)/200*Complex.normSq (stencilValue (squareStencil 1) x) +
    ((5:ℝ)/200*Complex.normSq (stencilValue (squareStencil 2) x) +
    ((15:ℝ)/200*Complex.normSq (stencilValue (squareStencil 3) x) +
      (10:ℝ)/200*Complex.normSq (stencilValue (squareStencil 4) x))))) = _
  rw [hFirst,hSecond,hThird]
  rw [hcos] at h2
  unfold layerFloor firstError secondError
  push_cast at h1 h2
  linear_combination h1+h2

theorem layerFloor_le_alpha (x : Cell) :
    layerFloor (cosine (g 1 0 0) x) ≤ alpha x := by
  rw [cosine,alpha_eq_layerFloor_plus_squares]
  have h1 := Complex.normSq_nonneg (firstError (mFourier (g 0 1 0) x) (mFourier (g 0 0 1) x))
  have h2 := Complex.normSq_nonneg (secondError (mFourier (g 1 0 0) x) (mFourier (g 0 0 1) x))
  have h3 := Complex.normSq_nonneg (stencilValue (squareStencil 3) x)
  have h4 := Complex.normSq_nonneg (stencilValue (squareStencil 4) x)
  linarith

def wellDrift (x : ℝ) : ℝ := 2*x*(a-b+2*b*x^2)/Real.sqrt (layerFloor x)

def wellDriftDerivative (y : ℝ) : ℝ :=
  2*(a*(a-b)+6*a*b*y+4*b^2*y^2)/(Real.sqrt (a+b*y))^3

private theorem layerFloor_pos (x : ℝ) : 0 < layerFloor x := by
  unfold layerFloor
  positivity

theorem hasDerivAt_wellDrift (x : ℝ) :
    HasDerivAt wellDrift (wellDriftDerivative (x^2)) x := by
  have hF : HasDerivAt layerFloor (2*b*x) x := by
    rw [show 2*b*x = b*(2*x) by ring]
    change HasDerivAt (fun w : ℝ => a+b*w^2) _ x
    simpa only [Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one] using
      ((hasDerivAt_pow 2 x).const_mul b).const_add a
  have hB : HasDerivAt (fun w : ℝ => a-b+2*b*w^2) (4*b*x) x := by
    rw [show 4*b*x = (2*b)*(2*x) by ring]
    simpa only [Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one] using
      ((hasDerivAt_pow 2 x).const_mul (2*b)).const_add (a-b)
  have hp := layerFloor_pos x
  have hw : HasDerivAt (fun w : ℝ => 2*w*(a-b+2*b*w^2))
      (2*(a-b+2*b*x^2)+(2*x)*(4*b*x)) x := by
    have hw' := ((hasDerivAt_id x).const_mul (2:ℝ)).mul hB
    change HasDerivAt (fun w : ℝ => 2*w*(a-b+2*b*w^2)) _ x at hw'
    simpa only [id_eq,mul_one] using hw'
  have h := hw.div (hF.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'
  change HasDerivAt wellDrift _ x at h
  have hs := Real.sq_sqrt hp.le
  have hne := (Real.sqrt_pos.mpr hp).ne'
  have he : ((2*(a-b+2*b*x^2)+(2*x)*(4*b*x))*Real.sqrt (layerFloor x)-
      (2*x*(a-b+2*b*x^2))*(2*b*x/(2*Real.sqrt (layerFloor x)))) /
      (Real.sqrt (layerFloor x))^2 = wellDriftDerivative (x^2) := by
    unfold wellDriftDerivative
    change _ = 2*(a*(a-b)+6*a*b*x^2+4*b^2*(x^2)^2)/(Real.sqrt (layerFloor x))^3
    field_simp [hne]
    rw [hs]
    unfold layerFloor at *
    ring
  rwa [he] at h

private def wellDriftDerivativeSlope (y : ℝ) : ℝ :=
  (3*a*b*(3*a+b)+10*a*b^2*y+4*b^3*y^2)/(Real.sqrt (a+b*y))^5

private theorem hasDerivAt_wellDriftDerivative (y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt wellDriftDerivative (wellDriftDerivativeSlope y) y := by
  have hp : 0 < a+b*y := by positivity
  have hn : HasDerivAt (fun z : ℝ => 2*(a*(a-b)+6*a*b*z+4*b^2*z^2))
      (2*(6*a*b+8*b^2*y)) y := by
    have h₁ := ((hasDerivAt_id y).const_mul (6*a*b)).const_add (a*(a-b))
    have h₂ := (hasDerivAt_pow 2 y).const_mul (4*b^2)
    rw [show 8*b^2*y = (4*b^2)*(2*y) by ring]
    simpa only [Pi.add_apply,id_eq,mul_one,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one]
      using (h₁.add h₂).const_mul (2:ℝ)
  have hb : HasDerivAt (fun z : ℝ => a+b*z) b y := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul b).const_add a
  have hd := (hb.sqrt hp.ne').pow 3
  have hs := Real.sq_sqrt hp.le
  have hsne := (Real.sqrt_pos.mpr hp).ne'
  have h := hn.div hd (pow_ne_zero _ hsne)
  change HasDerivAt wellDriftDerivative _ y at h
  have he : ((2*(6*a*b+8*b^2*y))*Real.sqrt (a+b*y)^3-
      (2*(a*(a-b)+6*a*b*y+4*b^2*y^2))*
        (3*Real.sqrt (a+b*y)^2*(b/(2*Real.sqrt (a+b*y))))) /
      (Real.sqrt (a+b*y)^3)^2 = wellDriftDerivativeSlope y := by
    unfold wellDriftDerivativeSlope
    field_simp [hsne]
    ring_nf
    have hs' : Real.sqrt (1/50 + y*(49/760))^2 = 1/50 + y*(49/760) := Real.sq_sqrt (by positivity)
    rw [hs']
    ring
  simp only [Pi.pow_apply,Nat.cast_ofNat,show (3:ℕ)-1 = 2 by decide] at h
  rwa [he] at h

theorem wellDriftDerivative_monotone : MonotoneOn wellDriftDerivative (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro y hy
    exact (hasDerivAt_wellDriftDerivative y hy.1).continuousAt.continuousWithinAt
  · intro y hy
    exact (hasDerivAt_wellDriftDerivative y (interior_subset hy).1).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [(hasDerivAt_wellDriftDerivative y (interior_subset hy).1).deriv]
    have h0 : 0 ≤ y := (interior_subset hy).1
    unfold wellDriftDerivativeSlope
    positivity

private theorem endpoint_lower : (-2 : ℝ) < wellDriftDerivative 0 := by
  have hs : (7/50 : ℝ) < Real.sqrt a := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ a)]
    norm_num
  have hs3 := pow_lt_pow_left₀ hs (by norm_num : (0:ℝ) ≤ 7/50) (by decide : (3:ℕ) ≠ 0)
  unfold wellDriftDerivative
  simp only [mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  apply (lt_div_iff₀ (by positivity : 0 < (Real.sqrt a)^3)).mpr
  norm_num at hs3 ⊢
  linarith only [hs3]

private theorem endpoint_upper : wellDriftDerivative 1 < (2 : ℝ) := by
  have hs : (29/100 : ℝ) < Real.sqrt (a+b) := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ a+b)]
    norm_num
  have hs3 := pow_lt_pow_left₀ hs (by norm_num : (0:ℝ) ≤ 29/100) (by decide : (3:ℕ) ≠ 0)
  unfold wellDriftDerivative
  simp only [mul_one,one_pow]
  apply (div_lt_iff₀ (by positivity : 0 < (Real.sqrt (a+b))^3)).mpr
  norm_num at hs3 ⊢
  linarith only [hs3]

theorem wellDriftDerivative_bounds {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    -2 < wellDriftDerivative y ∧ wellDriftDerivative y < 2 := by
  exact ⟨endpoint_lower.trans_le (wellDriftDerivative_monotone (by norm_num) hy hy.1),
    (wellDriftDerivative_monotone hy (by norm_num) hy.2).trans_lt endpoint_upper⟩

private theorem wellDrift_one : wellDrift 1 = 2*Real.sqrt (a+b) := by
  let s := Real.sqrt (a+b)
  have hs : s^2 = a+b := Real.sq_sqrt (by norm_num)
  have hne : s ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < a+b)).ne'
  unfold wellDrift layerFloor
  simp only [mul_one,one_pow]
  change 2*(a-b+2*b)/s = 2*s
  rw [show a-b+2*b = s^2 by rw [hs]; ring]
  field_simp [hne]

theorem wellDrift_lower {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    2*Real.sqrt (a+b)-2*(1-x) ≤ wellDrift x := by
  let K (z : ℝ) := wellDrift z-2*z
  have hd (z : ℝ) : HasDerivAt K (wellDriftDerivative (z^2)-2) z := by
    have hh := (hasDerivAt_wellDrift z).sub ((hasDerivAt_id z).const_mul (2:ℝ))
    change HasDerivAt K _ z at hh
    simpa only [mul_one] using hh
  have ha : AntitoneOn K (Icc (-1:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z _
      exact (hd z).continuousAt.continuousWithinAt
    · intro z _
      exact (hd z).differentiableAt.differentiableWithinAt
    · intro z hz
      have hm := interior_subset hz
      have hplus : 0 ≤ 1+z := by linarith only [hm.1]
      have hprod := mul_nonneg (sub_nonneg.mpr hm.2) hplus
      have hz2 : z^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith only [hprod]⟩
      rw [(hd z).deriv]
      exact sub_nonpos.mpr (wellDriftDerivative_bounds hz2).2.le
  have h := ha hx (by norm_num : (1:ℝ) ∈ Icc (-1:ℝ) 1) hx.2
  dsimp [K] at h
  rw [wellDrift_one] at h
  linarith

theorem layerFloor_cos_add_pi (t : ℝ) : layerFloor (Real.cos (t+Real.pi)) = layerFloor (Real.cos t) := by
  rw [Real.cos_add_pi]
  simp only [layerFloor,neg_sq]

private def crossFactor (t : ℝ) : ℝ :=
  2 * Real.sqrt (layerFloor (Real.cos t)) * Real.sin t

theorem hasDerivAt_crossFactor (t : ℝ) : HasDerivAt crossFactor (wellDrift (Real.cos t)) t := by
  have hL : HasDerivAt (fun r => layerFloor (Real.cos r)) (-2*b*Real.cos t*Real.sin t) t := by
    rw [show -2*b*Real.cos t*Real.sin t = b*(2*Real.cos t * -Real.sin t) by ring]
    simpa only [layerFloor,Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one]
      using (((Real.hasDerivAt_cos t).pow 2).const_mul b).const_add a
  have hp := layerFloor_pos (Real.cos t)
  have h := ((hL.sqrt hp.ne').const_mul 2).mul (Real.hasDerivAt_sin t)
  change HasDerivAt crossFactor _ t at h
  have hs := Real.sq_sqrt hp.le
  have hne := (Real.sqrt_pos.mpr hp).ne'
  have he : (2*(-2*b*Real.cos t*Real.sin t/(2*Real.sqrt (layerFloor (Real.cos t)))))*Real.sin t+
      (2*Real.sqrt (layerFloor (Real.cos t)))*Real.cos t = wellDrift (Real.cos t) := by
    unfold wellDrift
    field_simp [hne]
    rw [hs]
    unfold layerFloor
    ring_nf
    have hsin : Real.sin t ^ 2 = 1-Real.cos t ^ 2 := by nlinarith only [Real.sin_sq_add_cos_sq t]
    rw [hsin]
    ring
  rwa [he] at h

private def massDerivative (u v : ℂ) : ℝ := 2*(u.re*v.re+u.im*v.im)

private theorem hasDerivAt_normSq {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun r => Complex.normSq (f r)) (massDerivative (f t) v) t := by
  have hr : HasDerivAt (fun r => (f r).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hi : HasDerivAt (fun r => (f r).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hh := (hr.mul hr).add (hi.mul hi)
  change HasDerivAt (fun r => Complex.normSq (f r)) _ t at hh
  convert hh using 1
  unfold massDerivative
  ring

def twistedDerivative (ξ : ℝ) (u v : ℂ) : ℂ := v + Complex.I*(ξ : ℂ)*u

private theorem normSq_wellSquare (p q ξ : ℝ) (u v : ℂ) :
    Complex.normSq ((p : ℂ)*twistedDerivative ξ u v + (q : ℂ)*u) =
      p^2*Complex.normSq (twistedDerivative ξ u v) + q^2*Complex.normSq u + p*q*massDerivative u v := by
  simp only [twistedDerivative,massDerivative,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,one_mul,zero_mul,sub_zero,zero_sub,zero_add,add_zero]
  ring

private theorem sharper_turningWell_interval_floor_phase (R ξ φ : ℝ)
    (hR : 0 ≤ R) (hφ : Real.sin φ = 0)
    (f f' : ℝ → ℂ) (hf : ∀ t, HasDerivAt f (f' t) t) (hcont : Continuous f') :
    (Real.sqrt (2*(a+b)*R)-1) * (∫ t in (0:ℝ)..2*Real.pi, Complex.normSq (f t)) ≤
      ∫ t in (0:ℝ)..2*Real.pi,
        4*layerFloor (Real.cos (t+φ))*Complex.normSq (twistedDerivative ξ (f t) (f' t)) +
          R*(1-Real.cos (t+φ))*Complex.normSq (f t) := by
  let q := Real.sqrt (R/2)
  let s := Real.sqrt (a+b)
  let M (t : ℝ) := Complex.normSq (f t)
  let E (t : ℝ) := 4*layerFloor (Real.cos (t+φ))*Complex.normSq (twistedDerivative ξ (f t) (f' t)) +
    R*(1-Real.cos (t+φ))*M t
  let K (t : ℝ) := wellDrift (Real.cos (t+φ))*M t+crossFactor (t+φ)*massDerivative (f t) (f' t)
  have hq : q^2 = R/2 := Real.sq_sqrt (by positivity)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hM : Continuous M := Complex.continuous_normSq.comp hfc
  have hE : Continuous E := by unfold E layerFloor twistedDerivative; fun_prop
  have hF : Continuous wellDrift := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_wellDrift x).continuousAt
  have hB : Continuous crossFactor := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_crossFactor x).continuousAt
  have hK : Continuous K := by unfold K massDerivative; fun_prop
  have hdiff (t : ℝ) : HasDerivAt (fun r => crossFactor (r+φ)*M r) (K t) t := by
    have hlin : HasDerivAt (fun r : ℝ => r+φ) 1 t := (hasDerivAt_id t).add_const φ
    have hphase : HasDerivAt (fun r => crossFactor (r+φ)) (wellDrift (Real.cos (t+φ))) t := by
      simpa only [Function.comp_def,mul_one] using (hasDerivAt_crossFactor (t+φ)).comp t hlin
    exact hphase.mul (hasDerivAt_normSq (hf t))
  have hK0 : (∫ t in (0:ℝ)..2*Real.pi, K t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x) (hK.intervalIntegrable _ _)]
    simp [crossFactor,Real.sin_add,hφ]
  have hpoint (t : ℝ) : 0 ≤ E t-(2*q*s-1)*M t+q*K t := by
    let c := Real.cos (t+φ)
    let S := Real.sqrt (layerFloor c)
    let W := ((2*S : ℝ) : ℂ)*twistedDerivative ξ (f t) (f' t) + ((q*Real.sin (t+φ) : ℝ) : ℂ)*f t
    have hS : S^2 = layerFloor c := Real.sq_sqrt (layerFloor_pos c).le
    have htrig : Real.sin (t+φ) ^ 2 + c^2 = 1 := Real.sin_sq_add_cos_sq (t+φ)
    have hbound : 0 ≤ wellDrift c-(2*s-2*(1-c)) :=
      sub_nonneg.mpr (wellDrift_lower ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    have heq : E t-(2*q*s-1)*M t+q*K t = Complex.normSq W +
        (q*(1-c)-1)^2*M t+q*(wellDrift c-(2*s-2*(1-c)))*M t := by
      change _ = Complex.normSq (((2*S : ℝ) : ℂ)*twistedDerivative ξ (f t) (f' t)+
        ((q*Real.sin (t+φ) : ℝ) : ℂ)*f t)+_+_
      rw [normSq_wellSquare]
      change 4*layerFloor c*Complex.normSq (twistedDerivative ξ (f t) (f' t))+
        R*(1-c)*M t-(2*q*s-1)*M t+
          q*(wellDrift c*M t+(2*S*Real.sin (t+φ))*massDerivative (f t) (f' t)) = _
      linear_combination -4*Complex.normSq (twistedDerivative ξ (f t) (f' t))*hS -
        2*(1-c)*M t*hq-q^2*M t*htrig
    rw [heq]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)))
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hbound) (Complex.normSq_nonneg _))
  have hI := intervalIntegral.integral_mono_on (μ := volume)
    (by positivity : (0:ℝ) ≤ 2*Real.pi) (f := fun _ => 0) (g := fun t => E t-(2*q*s-1)*M t+q*K t)
    intervalIntegrable_const (((hE.sub (hM.const_mul _)).add (hK.const_mul _)).intervalIntegrable _ _)
    (fun t _ => hpoint t)
  rw [intervalIntegral.integral_add (f := fun t => E t-(2*q*s-1)*M t)
      (g := fun t => q*K t) ((hE.sub (hM.const_mul _)).intervalIntegrable _ _)
      ((hK.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := E) (g := fun t => (2*q*s-1)*M t)
      (hE.intervalIntegrable _ _) ((hM.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hK0] at hI
  simp only [intervalIntegral.integral_zero,mul_zero,add_zero] at hI
  have hs : s^2 = a+b := Real.sq_sqrt (by positivity)
  have heq : 2*q*s = Real.sqrt (2*(a+b)*R) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,mul_pow,hq,hs,Real.sq_sqrt (by positivity)]
    ring
  rw [← heq]
  exact sub_nonneg.mp hI

/-- The strengthened well bound on one full angular period with a real
axial twist and either sign of the first angular harmonic. -/
theorem sharper_turningWell_interval_floor_sign (R ξ ε : ℝ) (hR : 0 ≤ R) (hε : ε^2 = 1)
    (f f' : ℝ → ℂ) (hf : ∀ t, HasDerivAt f (f' t) t) (hcont : Continuous f') :
    (Real.sqrt (2*(a+b)*R)-1) * (∫ t in (0:ℝ)..2*Real.pi, Complex.normSq (f t)) ≤
      ∫ t in (0:ℝ)..2*Real.pi,
        4*layerFloor (Real.cos t)*Complex.normSq (twistedDerivative ξ (f t) (f' t)) +
          R*(1-ε*Real.cos t)*Complex.normSq (f t) := by
  rcases sq_eq_one_iff.mp hε with hε | hε
  · simpa [hε] using sharper_turningWell_interval_floor_phase R ξ 0 hR Real.sin_zero f f' hf hcont
  · simpa [hε, Real.cos_add_pi, layerFloor] using
      sharper_turningWell_interval_floor_phase R ξ Real.pi hR Real.sin_pi f f' hf hcont

/-- The strengthened bound for the well centered at zero. -/
theorem sharper_turningWell_interval_floor (R ξ : ℝ) (hR : 0 ≤ R)
    (f f' : ℝ → ℂ) (hf : ∀ t, HasDerivAt f (f' t) t) (hcont : Continuous f') :
    (Real.sqrt (2*(a+b)*R)-1) * (∫ t in (0:ℝ)..2*Real.pi, Complex.normSq (f t)) ≤
      ∫ t in (0:ℝ)..2*Real.pi,
        4*layerFloor (Real.cos t)*Complex.normSq (twistedDerivative ξ (f t) (f' t)) +
          R*(1-Real.cos t)*Complex.normSq (f t) := by
  simpa using sharper_turningWell_interval_floor_sign R ξ 1 hR (by norm_num) f f' hf hcont

end PeriodicAcoustic.R065
