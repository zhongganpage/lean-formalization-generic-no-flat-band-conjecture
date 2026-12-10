import PeriodicAcoustic.Class540LowerComparison
import PeriodicAcoustic.CosineResistance

/-! Exact interval resistances for the Class 540 comparison. A factorization
of the positive quartic avoids substitutions across a tangent pole. -/

noncomputable section

open AddCircle MeasureTheory

namespace PeriodicAcoustic.Class540

private def affineSinSq (a b t : ℝ) : ℝ :=
  a*Real.cos (Real.pi*t)^2+b*Real.sin (Real.pi*t)^2

private theorem affineSinSq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < affineSinSq a b t := by
  have h : min a b*(Real.cos (Real.pi*t)^2+Real.sin (Real.pi*t)^2) ≤ affineSinSq a b t := by
    unfold affineSinSq
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  rw [add_comm,Real.sin_sq_add_cos_sq,mul_one] at h
  exact (lt_min ha hb).trans_le h

private theorem continuous_affineSinSq_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun t => (affineSinSq a b t)⁻¹) := by
  apply Continuous.inv₀ _ (fun t => (affineSinSq_pos ha hb t).ne')
  unfold affineSinSq
  fun_prop

private theorem affineSinSq_periodic (a b : ℝ) : Function.Periodic (affineSinSq a b) 1 := by
  intro t
  simp only [affineSinSq,mul_add,mul_one,Real.cos_add_pi,Real.sin_add_pi,neg_sq]

private theorem fourier_two_re_real (t : ℝ) :
    (fourier (T := 1) (2 : ℤ) (t : AddCircle (1 : ℝ))).re =
      Real.cos (2*(Real.pi*(2*t))) := by
  rw [fourier_coe_apply]
  norm_num [Complex.exp_re,Complex.mul_re,Complex.mul_im]
  congr 1
  ring

/-- Exact reciprocal integral of a positive affine sine-square coefficient. -/
theorem affineSinSquared_resistance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l : ℝ) :
    (∫ t in l..l+1, (a*Real.cos (Real.pi*t)^2+b*Real.sin (Real.pi*t)^2)⁻¹) =
      (Real.sqrt (a*b))⁻¹ := by
  let p := Real.sqrt a
  let q := Real.sqrt b
  let s := p+q
  let r := (p-q)/s
  let L := s^2/4
  let F (t : ℝ) := (affineSinSq a b t)⁻¹
  have hp : 0 < p := Real.sqrt_pos.mpr ha
  have hq : 0 < q := Real.sqrt_pos.mpr hb
  have hp2 : p^2 = a := Real.sq_sqrt ha.le
  have hq2 : q^2 = b := Real.sq_sqrt hb.le
  have hs : 0 < s := add_pos hp hq
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : |r| < 1 := by
    apply abs_lt.mpr
    constructor
    · apply (lt_div_iff₀ hs).mpr
      dsimp [s]
      linarith only [hp]
    · apply (div_lt_iff₀ hs).mpr
      dsimp [s]
      linarith only [hq]
  have hplus : 1+r = 2*p/s := by
    dsimp only [r]
    field_simp [hs.ne']
    dsimp [s]
    ring
  have hminus : 1-r = 2*q/s := by
    dsimp only [r]
    field_simp [hs.ne']
    dsimp [s]
    ring
  have hpL : L*(1+r)^2=a := by
    rw [hplus, ← hp2]
    dsimp only [L]
    field_simp [hs.ne']
    ring
  have hqL : L*(1-r)^2=b := by
    rw [hminus, ← hq2]
    dsimp only [L]
    field_simp [hs.ne']
    ring
  have hprod : L*(1-r^2)=p*q := by
    rw [show 1-r^2=(1+r)*(1-r) by ring,hplus,hminus]
    dsimp only [L]
    field_simp [hs.ne']
    ring
  have hfactor (t : ℝ) :
      affineSinSq a b t = L*(1+2*r*Real.cos (2*(Real.pi*t))+r^2) := by
    let θ := Real.pi*t
    have hcos : Real.cos (2*θ) = Real.cos θ^2-Real.sin θ^2 := by
      rw [Real.cos_two_mul]
      linarith only [Real.sin_sq_add_cos_sq θ]
    change a*Real.cos θ^2+b*Real.sin θ^2 = L*(1+2*r*Real.cos (2*θ)+r^2)
    rw [← hpL,← hqL,hcos]
    linear_combination (L*(1+r^2))*Real.sin_sq_add_cos_sq θ
  let f (x : AddCircle (1 : ℝ)) :=
    (1+2*r*(fourier (2 : ℤ) x).re+r^2)⁻¹
  have hbase : (∫ t in (0:ℝ)..1, f (t : AddCircle (1 : ℝ))) = (1-r^2)⁻¹ := by
    have h := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 f
    rw [zero_add] at h
    have hhaar : (∫ x, f x ∂AddCircle.haarAddCircle) = ∫ x, f x := by
      simp [AddCircle.integral_haarAddCircle]
    exact h.trans (hhaar.symm.trans (Class49.cosineFactor_resistance r hr))
  have hreduce (t : ℝ) : f (t : AddCircle (1 : ℝ)) = L*F (2*t) := by
    change (1+2*r*(fourier (2 : ℤ) (t : AddCircle (1 : ℝ))).re+r^2)⁻¹ =
      L*(affineSinSq a b (2*t))⁻¹
    rw [fourier_two_re_real,hfactor,mul_inv_rev]
    have hconst (w : ℝ) : w = L*(w*L⁻¹) := by
      rw [mul_left_comm L w,mul_inv_cancel₀ hL.ne',mul_one]
    exact hconst _
  have hperiodic : Function.Periodic F 1 := fun t =>
    congrArg Inv.inv (affineSinSq_periodic a b t)
  have hperiod : (∫ t in (0:ℝ)..2, F t) = 2*(∫ t in (0:ℝ)..1, F t) := by
    have h := hperiodic.intervalIntegral_add_zsmul_eq 2 0
      (fun u v => (continuous_affineSinSq_inv ha hb).intervalIntegrable u v)
    simpa only [zsmul_eq_mul,Int.cast_ofNat,mul_one,zero_add] using h
  have hscale : (∫ t in (0:ℝ)..1, F (2*t)) = ∫ t in (0:ℝ)..1, F t := by
    rw [intervalIntegral.integral_comp_mul_left F (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [mul_zero,mul_one,hperiod,smul_eq_mul]
    ring
  simp_rw [hreduce] at hbase
  rw [intervalIntegral.integral_const_mul,hscale] at hbase
  change (∫ t in l..l+1, F t) = _
  rw [hperiodic.intervalIntegral_add_eq l 0,zero_add,
    ← mul_right_inj' hL.ne', hbase,Real.sqrt_mul ha.le]
  change (1-r^2)⁻¹ = L*(p*q)⁻¹
  rw [← hprod,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hL.ne',mul_one]

/-- The short-cell comparison coefficient in physical coordinates. -/
def trialConductivity (ε δ s : ℝ) : ℝ :=
  alpha ε δ + upperCoefficient*Real.sin (Real.pi*s)^2

theorem trialConductivity_resistance {ε δ : ℝ} (hα : 0 < alpha ε δ) :
    (∫ s in (-(1/2):ℝ)..1/2, (trialConductivity ε δ s)⁻¹) = trialResistance ε δ := by
  have hb : 0 < upperCoefficient+alpha ε δ := by unfold upperCoefficient; linarith
  have h := affineSinSquared_resistance hα hb (-(1/2) : ℝ)
  have he (t : ℝ) :
      alpha ε δ * Real.cos (Real.pi*t)^2 +
        (upperCoefficient+alpha ε δ)*Real.sin (Real.pi*t)^2 = trialConductivity ε δ t := by
    unfold trialConductivity
    linear_combination (alpha ε δ)*Real.sin_sq_add_cos_sq (Real.pi*t)
  simpa only [he,show (-(1/2):ℝ)+1=1/2 by norm_num,trialResistance,trialConductance] using h

private theorem lowerAxialConductivity_quartic (ε δ t : ℝ) :
    lowerAxialConductivity ε δ t =
      ε*Real.cos (Real.pi*t)^4 + alpha ε δ*Real.sin (Real.pi*t)^4 +
        (1+2*ε)*Real.cos (Real.pi*t)^2*Real.sin (Real.pi*t)^2 := by
  unfold lowerAxialConductivity alpha
  linear_combination
    -ε*(1+Real.sin (Real.pi*t)^2+Real.cos (Real.pi*t)^2)*Real.sin_sq_add_cos_sq (Real.pi*t)

private theorem lowerAxialConductivity_factor {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hδ₁ : δ < 1) :
    ∃ v V : ℝ, 0 < v ∧ v < V ∧ v*V = alpha ε δ ∧
      Real.sqrt ε*(v+V)=1+2*ε ∧
      ∀ t, lowerAxialConductivity ε δ t =
        affineSinSq (Real.sqrt ε) v t * affineSinSq (Real.sqrt ε) V t := by
  let a := Real.sqrt ε
  let B := 1+2*ε
  let α := alpha ε δ
  let D := B^2-4*ε*α
  let q := Real.sqrt D
  let v := (B-q)/(2*a)
  let V := (B+q)/(2*a)
  have hα : 0 < α := add_pos_of_pos_of_nonneg hε hδ
  have ha : 0 < a := Real.sqrt_pos.mpr hε
  have ha2 : a^2=ε := Real.sq_sqrt hε.le
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by
    have he : D = 1+4*ε*(1-δ) := by dsimp [D,B,α,alpha]; ring
    rw [he]
    positivity
  have hq : 0 < q := Real.sqrt_pos.mpr hD
  have hq2 : q^2=D := Real.sq_sqrt hD.le
  have hqB : q < B := by
    have hlt : D < B^2 := by dsimp [D]; linarith only [mul_pos (mul_pos (by norm_num : 0 < (4:ℝ)) hε) hα]
    exact (Real.sqrt_lt_sqrt hD.le hlt).trans_eq (Real.sqrt_sq hB.le)
  have hv : 0 < v := div_pos (sub_pos.mpr hqB) (by positivity)
  have hvV : v < V := by
    apply div_lt_div_of_pos_right _ (by positivity : 0 < 2*a)
    linarith only [hq]
  have hmul : v*V=α := by
    dsimp only [v,V]
    field_simp [ha.ne']
    dsimp only [D] at hq2
    nlinarith only [hq2,congrArg (fun z : ℝ => z*α) ha2]
  have hsum : a*(v+V)=B := by
    dsimp only [v,V]
    field_simp [ha.ne']
    ring
  refine ⟨v,V,hv,hvV,hmul,hsum,fun t => ?_⟩
  rw [lowerAxialConductivity_quartic]
  change ε*Real.cos (Real.pi*t)^4 + α*Real.sin (Real.pi*t)^4 +
      B*Real.cos (Real.pi*t)^2*Real.sin (Real.pi*t)^2 =
    affineSinSq a v t * affineSinSq a V t
  rw [← ha2,← hmul,← hsum]
  unfold affineSinSq
  ring

private theorem affineSinSq_inv_partial_fraction {a v V : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hvV : v < V) (t : ℝ) :
    (affineSinSq a v t * affineSinSq a V t)⁻¹ =
      (V-a)/(a*(V-v))*(affineSinSq a V t)⁻¹ +
        (a-v)/(a*(V-v))*(affineSinSq a v t)⁻¹ := by
  have h1 := (affineSinSq_pos ha hv t).ne'
  have h2 := (affineSinSq_pos ha (hv.trans hvV) t).ne'
  have hg := sub_ne_zero.mpr hvV.ne'
  field_simp [ha.ne',hg,h1,h2]
  unfold affineSinSq
  linear_combination -a*(V-v)*Real.sin_sq_add_cos_sq (Real.pi*t)

private theorem resistance_partial_fraction_algebra {a m x y : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hx : 0 < x) (hxy : x < y) :
    (y^2-a)/(a*(y^2-x^2))*(m*y)⁻¹ +
        (a-x^2)/(a*(y^2-x^2))*(m*x)⁻¹ =
      (a⁻¹+(x*y)⁻¹)/(m*(x+y)) := by
  have hy : 0 < y := hx.trans hxy
  have hgap : y^2-x^2 ≠ 0 := sub_ne_zero.mpr
    ((pow_lt_pow_left₀ hxy hx.le (by decide : (2:ℕ) ≠ 0)).ne')
  have hsum : 0 < x+y := add_pos hx hy
  field_simp [ha.ne',hm.ne',hx.ne',hy.ne',hgap,hsum.ne']
  ring

/-- The closed resistance expression used for the periodic gap. The
factorization applies for every `δ < 1`, including the full Class 540 range. -/
theorem lowerAxialConductivity_resistance {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hδ₁ : δ < 1) :
    (∫ t in (0:ℝ)..1, (lowerAxialConductivity ε δ t)⁻¹) = periodicResistance ε δ := by
  obtain ⟨v,V,hv,hvV,hmul,hsum,hfactor⟩ := lowerAxialConductivity_factor hε hδ hδ₁
  let a := Real.sqrt ε
  let b := Real.sqrt (alpha ε δ)
  let m := Real.sqrt a
  let x := Real.sqrt v
  let y := Real.sqrt V
  let A := (V-a)/(a*(V-v))
  let B := (a-v)/(a*(V-v))
  have ha : 0 < a := Real.sqrt_pos.mpr hε
  have hm : 0 < m := Real.sqrt_pos.mpr ha
  have hx : 0 < x := Real.sqrt_pos.mpr hv
  have hxy : x < y := Real.sqrt_lt_sqrt hv.le hvV
  have hb : 0 < b := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε hδ)
  have hx2 : x^2=v := Real.sq_sqrt hv.le
  have hy2 : y^2=V := Real.sq_sqrt (hv.trans hvV).le
  have hm2 : m^2=a := Real.sq_sqrt ha.le
  have hpro : x*y=b := by
    change Real.sqrt v * Real.sqrt V = _
    rw [← Real.sqrt_mul hv.le,hmul]
  have hden : Real.sqrt (1+2*ε+2*Real.sqrt (ε*alpha ε δ)) = m*(x+y) := by
    rw [Real.sqrt_mul hε.le]
    change Real.sqrt (1+2*ε+2*(a*b)) = _
    have hsq : (m*(x+y))^2 = 1+2*ε+2*(a*b) := by
      rw [mul_pow,hm2,show (x+y)^2=x^2+y^2+2*(x*y) by ring,hx2,hy2,hpro,mul_add,hsum]
      ring
    rw [← hsq,Real.sqrt_sq (by positivity)]
  have hfun (t : ℝ) :
      (lowerAxialConductivity ε δ t)⁻¹ =
        A*(affineSinSq a V t)⁻¹+B*(affineSinSq a v t)⁻¹ := by
    rw [hfactor]
    exact affineSinSq_inv_partial_fraction ha hv hvV t
  have hi₁ : IntervalIntegrable (fun t => A*(affineSinSq a V t)⁻¹) volume (0:ℝ) 1 :=
    (continuous_const.mul (continuous_affineSinSq_inv ha (hv.trans hvV))).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun t => B*(affineSinSq a v t)⁻¹) volume (0:ℝ) 1 :=
    (continuous_const.mul (continuous_affineSinSq_inv ha hv)).intervalIntegrable _ _
  have hr₁ : (∫ t in (0:ℝ)..1, (affineSinSq a V t)⁻¹) = (m*y)⁻¹ := by
    simpa only [affineSinSq,zero_add,Real.sqrt_mul ha.le] using
      affineSinSquared_resistance ha (hv.trans hvV) 0
  have hr₂ : (∫ t in (0:ℝ)..1, (affineSinSq a v t)⁻¹) = (m*x)⁻¹ := by
    simpa only [affineSinSq,zero_add,Real.sqrt_mul ha.le] using
      affineSinSquared_resistance ha hv 0
  simp_rw [hfun]
  rw [intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hr₁,hr₂]
  change A*(m*y)⁻¹+B*(m*x)⁻¹ =
    (a⁻¹+b⁻¹)/Real.sqrt (1+2*ε+2*Real.sqrt (ε*alpha ε δ))
  rw [hden]
  simpa only [hx2,hy2,hpro,A,B] using resistance_partial_fraction_algebra ha hm hx hxy

end PeriodicAcoustic.Class540
