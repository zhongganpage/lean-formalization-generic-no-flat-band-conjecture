import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! A regularized ground-state proof of the weighted Poincaré gap for
`sin²(πt)` on the unit interval. The primitive vanishes at both endpoints,
so the regularized integration by parts has no boundary term. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PeriodicAcoustic

private def sineWeight (t : ℝ) : ℝ := Real.sin (Real.pi*t)

private def cosineWeight (t : ℝ) : ℝ := Real.cos (Real.pi*t)

private theorem sineWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ sineWeight t :=
  Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg Real.pi_pos.le ht.1,by nlinarith only [mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le]⟩

private theorem sineWeight_hasDerivAt (t : ℝ) :
    HasDerivAt sineWeight (Real.pi*cosineWeight t) t := by
  have h := ((hasDerivAt_id t).const_mul Real.pi).sin
  unfold sineWeight cosineWeight
  simpa [mul_comm] using h

private theorem cosineWeight_hasDerivAt (t : ℝ) :
    HasDerivAt cosineWeight (-Real.pi*sineWeight t) t := by
  have h := ((hasDerivAt_id t).const_mul Real.pi).cos
  unfold cosineWeight sineWeight
  simpa [mul_comm,neg_mul] using h

private theorem sineWeight_continuous : Continuous sineWeight :=
  continuous_iff_continuousAt.mpr fun t => (sineWeight_hasDerivAt t).continuousAt

private theorem cosineWeight_continuous : Continuous cosineWeight :=
  continuous_iff_continuousAt.mpr fun t => (cosineWeight_hasDerivAt t).continuousAt

private def groundLogDerivative (η t : ℝ) : ℝ :=
  (Real.pi/2)*cosineWeight t/(sineWeight t+η)

private def groundLogDerivativePrime (η t : ℝ) : ℝ :=
  ((Real.pi/2)*(-Real.pi*sineWeight t)*(sineWeight t+η) -
    (Real.pi/2)*cosineWeight t*(Real.pi*cosineWeight t))/(sineWeight t+η)^2

private theorem groundLogDerivative_hasDerivAt {η t : ℝ} (hη : 0 < η)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (groundLogDerivative η) (groundLogDerivativePrime η t) t :=
  ((cosineWeight_hasDerivAt t).const_mul (Real.pi/2)).div
    ((sineWeight_hasDerivAt t).add_const η) (add_pos_of_nonneg_of_pos (sineWeight_nonneg ht) hη).ne'

private theorem groundLogDerivative_continuousOn {η : ℝ} (hη : 0 < η) :
    ContinuousOn (groundLogDerivative η) (Icc (0 : ℝ) 1) :=
  fun _ ht => (groundLogDerivative_hasDerivAt hη ht).continuousAt.continuousWithinAt

private theorem groundLogDerivativePrime_continuousOn {η : ℝ} (hη : 0 < η) :
    ContinuousOn (groundLogDerivativePrime η) (Icc (0 : ℝ) 1) := by
  unfold groundLogDerivativePrime
  apply ContinuousOn.div
  · exact (((continuous_const.mul (continuous_const.mul sineWeight_continuous)).mul
      (sineWeight_continuous.add continuous_const)).sub
      ((continuous_const.mul cosineWeight_continuous).mul
        (continuous_const.mul cosineWeight_continuous))).continuousOn
  · exact ((sineWeight_continuous.add continuous_const).pow 2).continuousOn
  · exact fun t ht => pow_ne_zero _ (add_pos_of_nonneg_of_pos (sineWeight_nonneg ht) hη).ne'

private theorem groundLogDerivative_lower {η t : ℝ} (hη : 0 < η)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.pi^2/4/(sineWeight t+η)^2 ≤
      -groundLogDerivativePrime η t - groundLogDerivative η t ^ 2 := by
  have hs := sineWeight_nonneg ht
  have hden := add_pos_of_nonneg_of_pos hs hη
  have htrig : sineWeight t ^ 2 + cosineWeight t ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have heq : (-groundLogDerivativePrime η t-groundLogDerivative η t^2)*(sineWeight t+η)^2 =
      Real.pi^2/4*(1+sineWeight t^2+2*η*sineWeight t) := by
    unfold groundLogDerivativePrime groundLogDerivative
    rw [← neg_div,div_pow,div_sub_div_same,div_mul_cancel₀ _ (pow_ne_zero 2 hden.ne')]
    linear_combination (Real.pi^2/4)*htrig
  apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
  rw [heq]
  calc
    _ = (Real.pi^2/4)*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (sineWeight t),mul_nonneg hη.le hs]) (by positivity)

/-- The regularized Hardy inequality for primitives vanishing at the two
endpoints. The denominator is positive even at the endpoints. -/
theorem sineRegularized_hardy (G D : ℝ → ℝ) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt G (D t) t) (h₀ : G 0 = 0) (h₁ : G 1 = 0)
    {η : ℝ} (hη : 0 < η) :
    (Real.pi^2/4)*(∫ t in (0:ℝ)..1, (G t/(Real.sin (Real.pi*t)+η))^2) ≤
      ∫ t in (0:ℝ)..1, D t^2 := by
  let W := groundLogDerivative η
  let W' := groundLogDerivativePrime η
  let bd (t : ℝ) := W' t*G t^2+W t*(2*G t*D t)
  let q (t : ℝ) := (G t/(sineWeight t+η))^2
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hG₂ (t : ℝ) : HasDerivAt (fun x => G x^2) (2*G t*D t) t := by
    change HasDerivAt (G^2) _ t
    simpa using (hder t).pow 2
  have hden (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < sineWeight t+η :=
    add_pos_of_nonneg_of_pos (sineWeight_nonneg ht) hη
  have hq : ContinuousOn q (Icc (0:ℝ) 1) :=
    (hGc.continuousOn.div (sineWeight_continuous.add continuous_const).continuousOn
      (fun t ht => (hden t ht).ne')).pow 2
  have hW' : ContinuousOn W' (Icc (0:ℝ) 1) := groundLogDerivativePrime_continuousOn hη
  have hprod : Continuous (fun t => 2*G t*D t) := (continuous_const.mul hGc).mul hD
  have hbd : ContinuousOn bd (Icc (0:ℝ) 1) :=
    (hW'.mul (hGc.pow 2).continuousOn).add
      ((groundLogDerivative_continuousOn hη).mul hprod.continuousOn)
  have hzero : (∫ t in (0:ℝ)..1, bd t) = 0 := by
    have hb := intervalIntegral.integral_deriv_mul_eq_sub (a := (0:ℝ)) (b := 1)
      (u := W) (v := fun t => G t^2) (u' := W') (v' := fun t => 2*G t*D t)
      (fun t ht => groundLogDerivative_hasDerivAt hη (by simpa [uIcc_of_le zero_le_one] using ht))
      (fun t _ => hG₂ t)
      (hW'.intervalIntegrable_of_Icc zero_le_one) (hprod.intervalIntegrable _ _)
    simpa only [bd,h₀,h₁,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] using hb
  have hpoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (Real.pi^2/4)*q t ≤ D t^2-bd t := by
    have hcoef := mul_le_mul_of_nonneg_right (groundLogDerivative_lower hη ht) (sq_nonneg (G t))
    calc
      _ = (Real.pi^2/4/(sineWeight t+η)^2)*G t^2 := by unfold q; rw [div_pow]; ring
      _ ≤ (-W' t-W t^2)*G t^2 := hcoef
      _ ≤ (D t-W t*G t)^2 + (-W' t-W t^2)*G t^2 := le_add_of_nonneg_left (sq_nonneg _)
      _ = _ := by unfold bd; ring
  have hqi : IntervalIntegrable q volume (0:ℝ) 1 :=
    hq.intervalIntegrable_of_Icc zero_le_one
  have hbdi : IntervalIntegrable bd volume (0:ℝ) 1 :=
    hbd.intervalIntegrable_of_Icc zero_le_one
  have hdi : IntervalIntegrable (fun t => D t^2) volume (0:ℝ) 1 := (hD.pow 2).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on zero_le_one (hqi.const_mul (Real.pi^2/4))
    (hdi.sub hbdi) hpoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hdi hbdi,hzero,sub_zero] at h
  exact h

/-- The regularized weighted Poincaré estimate. A second square estimate
combines the primitive bound and integration by parts. -/
theorem sineRegularized_poincare_real (F D : ℝ → ℝ) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) (hmean : (∫ t in (0:ℝ)..1, F t) = 0)
    {η : ℝ} (hη : 0 < η) :
    (Real.pi^2/4)*(∫ t in (0:ℝ)..1, F t^2) ≤
      ∫ t in (0:ℝ)..1, (Real.sin (Real.pi*t)+η)^2*D t^2 := by
  let C := Real.pi^2/4
  let G (t : ℝ) := ∫ x in (0:ℝ)..t, F x
  let p (t : ℝ) := G t/(sineWeight t+η)
  let q (t : ℝ) := (sineWeight t+η)*D t
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hG (t : ℝ) : HasDerivAt G (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have hG₀ : G 0 = 0 := by simp [G]
  have hG₁ : G 1 = 0 := hmean
  have hden (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < sineWeight t+η :=
    add_pos_of_nonneg_of_pos (sineWeight_nonneg ht) hη
  have hp : ContinuousOn p (Icc (0:ℝ) 1) :=
    hGc.continuousOn.div (sineWeight_continuous.add continuous_const).continuousOn
      (fun t ht => (hden t ht).ne')
  have hpc : IntervalIntegrable (fun t => p t^2) volume (0:ℝ) 1 :=
    (hp.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hq : Continuous q := (sineWeight_continuous.add continuous_const).mul hD
  have hqc : IntervalIntegrable (fun t => q t^2) volume (0:ℝ) 1 := (hq.pow 2).intervalIntegrable _ _
  have hGD : IntervalIntegrable (fun t => G t*D t) volume (0:ℝ) 1 :=
    (hGc.mul hD).intervalIntegrable _ _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      -(2*C)*(G t*D t) ≤ C^2*p t^2+q t^2 := by
    have he : p t*q t = G t*D t := by
      unfold p q
      field_simp [(hden t ht).ne']
    nlinarith only [sq_nonneg (C*p t+q t),congrArg (fun z : ℝ => (2*C)*z) he]
  have hineq := intervalIntegral.integral_mono_on zero_le_one (hGD.const_mul (-(2*C)))
    ((hpc.const_mul (C^2)).add hqc) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hpc.const_mul (C^2)) hqc,
    intervalIntegral.integral_const_mul] at hineq
  have hb := intervalIntegral.integral_deriv_mul_eq_sub (a := (0:ℝ)) (b := 1)
    (u := G) (v := F) (u' := F) (v' := D)
    (fun t _ => hG t) (fun t _ => hder t) (hF.intervalIntegrable _ _) (hD.intervalIntegrable _ _)
  have hparts : (∫ t in (0:ℝ)..1, F t^2)+(∫ t in (0:ℝ)..1, G t*D t) = 0 := by
    have hFF : IntervalIntegrable (fun t => F t * F t) volume (0:ℝ) 1 :=
      (hF.mul hF).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hFF hGD] at hb
    simpa only [← pow_two,hG₀,hG₁,zero_mul,sub_zero] using hb
  have hHardy : C*(∫ t in (0:ℝ)..1, p t^2) ≤ ∫ t in (0:ℝ)..1, F t^2 :=
    sineRegularized_hardy G F hF hG hG₀ hG₁ hη
  have hcHardy := mul_le_mul_of_nonneg_left hHardy hC
  have hcParts := congrArg (fun t : ℝ => C*t) hparts
  have hr : C*(∫ t in (0:ℝ)..1, F t^2) ≤ ∫ t in (0:ℝ)..1, q t^2 := by
    nlinarith only [hineq,hcHardy,hcParts]
  simpa only [C,q,sineWeight,mul_pow] using hr

/-- The exact `π²/4` Poincaré bound for mean-zero real profiles. The
regularized energy depends polynomially on the regularization. -/
theorem sineSquared_poincare_real (F D : ℝ → ℝ) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) (hmean : (∫ t in (0:ℝ)..1, F t) = 0) :
    (Real.pi^2/4)*(∫ t in (0:ℝ)..1, F t^2) ≤ ∫ t in (0:ℝ)..1, (Real.sin (Real.pi*t))^2*D t^2 := by
  let A := ∫ t in (0:ℝ)..1, (sineWeight t)^2*D t^2
  let B := ∫ t in (0:ℝ)..1, sineWeight t*D t^2
  let C := ∫ t in (0:ℝ)..1, D t^2
  let P (η : ℝ) := A+2*η*B+η^2*C
  have hA : IntervalIntegrable (fun t => (sineWeight t)^2*D t^2) volume (0:ℝ) 1 :=
    ((sineWeight_continuous.pow 2).mul (hD.pow 2)).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t => sineWeight t*D t^2) volume (0:ℝ) 1 :=
    (sineWeight_continuous.mul (hD.pow 2)).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun t => D t^2) volume (0:ℝ) 1 :=
    (hD.pow 2).intervalIntegrable _ _
  have hP (η : ℝ) : (∫ t in (0:ℝ)..1, (sineWeight t+η)^2*D t^2) = P η := by
    calc
      _ = ∫ t in (0:ℝ)..1, (sineWeight t)^2*D t^2+(2*η)*(sineWeight t*D t^2)+η^2*D t^2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hA.add (hB.const_mul (2*η))) (hC.const_mul (η^2)),
          intervalIntegral.integral_add hA (hB.const_mul (2*η)),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hcont : Continuous P := by unfold P; fun_prop
  have hle : (Real.pi^2/4)*(∫ t in (0:ℝ)..1, F t^2) ≤ P 0 := by
    refine ge_of_tendsto (hcont.continuousAt.continuousWithinAt (s := Ioi (0:ℝ))) ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [← hP]
    exact sineRegularized_poincare_real F D hD hder hmean hη
  simpa only [P,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,A,sineWeight] using hle

/-- The `π²/4` weighted Poincaré gap for complex mean-zero profiles on
`[0,1]`, with no boundary condition on the profile. -/
theorem sineSquared_poincare (F D : ℝ → ℂ) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) (hmean : (∫ t in (0:ℝ)..1, F t) = 0) :
    (Real.pi^2/4)*(∫ t in (0:ℝ)..1, ‖F t‖^2) ≤ ∫ t in (0:ℝ)..1, (Real.sin (Real.pi*t))^2*‖D t‖^2 := by
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hFi : Integrable F (volume.restrict (Ioc (0:ℝ) 1)) :=
    (hF.intervalIntegrable (0:ℝ) 1).1
  have hr : (∫ t in (0:ℝ)..1, (F t).re) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      show (∫ t, (F t).re ∂volume.restrict (Ioc (0:ℝ) 1)) =
        (∫ t, F t ∂volume.restrict (Ioc (0:ℝ) 1)).re from integral_re hFi,
      ← intervalIntegral.integral_of_le zero_le_one,hmean,Complex.zero_re]
  have hi : (∫ t in (0:ℝ)..1, (F t).im) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      show (∫ t, (F t).im ∂volume.restrict (Ioc (0:ℝ) 1)) =
        (∫ t, F t ∂volume.restrict (Ioc (0:ℝ) 1)).im from integral_im hFi,
      ← intervalIntegral.integral_of_le zero_le_one,hmean,Complex.zero_im]
  have hre := sineSquared_poincare_real (fun t => (F t).re) (fun t => (D t).re)
    (Complex.continuous_re.comp hD) (fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hder t)) hr
  have him := sineSquared_poincare_real (fun t => (F t).im) (fun t => (D t).im)
    (Complex.continuous_im.comp hD) (fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hder t)) hi
  have hnorm (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]
  have he : Continuous (fun t => (Real.sin (Real.pi*t))^2) := sineWeight_continuous.pow 2
  have hFRe : IntervalIntegrable (fun t => (F t).re^2) volume (0:ℝ) 1 :=
    ((Complex.continuous_re.comp hF).pow 2).intervalIntegrable _ _
  have hFIm : IntervalIntegrable (fun t => (F t).im^2) volume (0:ℝ) 1 :=
    ((Complex.continuous_im.comp hF).pow 2).intervalIntegrable _ _
  have hDRe : IntervalIntegrable (fun t => (Real.sin (Real.pi*t))^2*(D t).re^2)
      volume (0:ℝ) 1 :=
    (he.mul ((Complex.continuous_re.comp hD).pow 2)).intervalIntegrable _ _
  have hDIm : IntervalIntegrable (fun t => (Real.sin (Real.pi*t))^2*(D t).im^2)
      volume (0:ℝ) 1 :=
    (he.mul ((Complex.continuous_im.comp hD).pow 2)).intervalIntegrable _ _
  simp_rw [hnorm,mul_add]
  rw [intervalIntegral.integral_add hFRe hFIm, intervalIntegral.integral_add hDRe hDIm,mul_add]
  exact add_le_add hre him

/-- The same gap on an arbitrary interval with the length-scaled sine weight. -/
theorem sineSquared_poincare_interval (F D : ℝ → ℂ) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) {l r : ℝ} (hlr : l < r)
    (hmean : (∫ t in l..r, F t) = 0) :
    (Real.pi^2/4)*(∫ t in l..r, ‖F t‖^2) ≤
      ∫ t in l..r, ((r-l)*Real.sin (Real.pi*((t-l)/(r-l))))^2*‖D t‖^2 := by
  let L := r-l
  let φ (t : ℝ) := l+L*t
  let ω (t : ℝ) := L*Real.sin (Real.pi*((t-l)/L))
  have hL : 0 < L := sub_pos.mpr hlr
  have hEnd : l+L = r := by dsimp [L]; ring
  have hφ (t : ℝ) : HasDerivAt φ L t := by
    have h := ((hasDerivAt_id t).const_mul L).const_add l
    simpa only [φ,id,mul_one] using h
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have hmean' : (∫ t in (0:ℝ)..1, F (φ t)) = 0 := by
    have h := intervalIntegral.integral_comp_add_mul (a := (0:ℝ)) (b := 1) F hL.ne' l
    simpa only [φ,mul_zero,add_zero,mul_one,hEnd,hmean,smul_zero] using h
  have hDc : Continuous (fun t => L • D (φ t)) := by
    change Continuous ((fun _ : ℝ => L) • (D ∘ φ))
    exact continuous_const.smul (hD.comp hφc)
  have h :=
    sineSquared_poincare (fun t => F (φ t)) (fun t => L • D (φ t))
      hDc
      (fun t => (hder (φ t)).scomp t (hφ t)) hmean'
  have hω (t : ℝ) : ω (φ t) = L*Real.sin (Real.pi*t) := by
    have ht : (φ t-l)/L=t := by
      apply (div_eq_iff hL.ne').mpr
      dsimp [φ]
      ring
    dsimp only [ω]
    rw [ht]
  have hweight (t : ℝ) :
      (Real.sin (Real.pi*t))^2*‖L • D (φ t)‖^2 = (ω (φ t))^2*‖D (φ t)‖^2 := by
    rw [hω,norm_smul,Real.norm_eq_abs,abs_of_pos hL]
    ring
  simp_rw [hweight] at h
  have hmass := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1)
    (fun t => ‖F t‖^2) L l
  have henergy := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1)
    (fun t => (ω t)^2*‖D t‖^2) L l
  change L * (∫ t in (0:ℝ)..1, ‖F (φ t)‖^2) = ∫ t in l+L*0..l+L*1, ‖F t‖^2 at hmass
  change L * (∫ t in (0:ℝ)..1, (ω (φ t))^2*‖D (φ t)‖^2) =
    ∫ t in l+L*0..l+L*1, (ω t)^2*‖D t‖^2 at henergy
  simp only [mul_zero,add_zero,mul_one,hEnd] at hmass henergy
  change (Real.pi^2/4)*(∫ t in l..r, ‖F t‖^2) ≤ ∫ t in l..r, (ω t)^2*‖D t‖^2
  rw [← hmass,← henergy,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h hL.le

/-- Variance form of the interval inequality, suitable for coordinate averaging. -/
theorem sineSquared_poincare_variance_interval (F D : ℝ → ℂ) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) {l r : ℝ} (hlr : l < r) :
    (Real.pi^2/4)*(∫ t in l..r, ‖F t-(r-l)⁻¹ • (∫ x in l..r, F x)‖^2) ≤
      ∫ t in l..r, ((r-l)*Real.sin (Real.pi*((t-l)/(r-l))))^2*‖D t‖^2 := by
  let mean := (r-l)⁻¹ • (∫ x in l..r, F x)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hmean : (∫ t in l..r, F t-mean) = 0 := by
    have hmean' : IntervalIntegrable (fun _ : ℝ => mean) volume l r :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable l r) hmean',
      intervalIntegral.integral_const]
    simp only [mean,smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr hlr.ne'),one_smul,sub_self]
  exact sineSquared_poincare_interval (fun t => F t-mean) D hD
    (fun t => (hder t).sub_const mean) hlr hmean

end PeriodicAcoustic
