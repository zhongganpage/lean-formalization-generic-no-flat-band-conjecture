import PeriodicAcoustic.Class540MaterialWindow
import PeriodicAcoustic.Class540TrialParameter
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A family of endpoint tapers that recovers the unmodified short-cell
resistance in the strict Class 540 comparison. -/

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace PeriodicAcoustic.Class540

private theorem general_upperCoefficient_pos : 0 < upperCoefficient := by norm_num [upperCoefficient]

/-- Even continuous tapers that vanish at the two joins and converge to
one off the endpoints of the short cell. -/
def endpointPowerTaper (n : ℕ) (s : ℝ) : ℝ :=
  max 0 (1-(2*s)^(2*(n+1)))

private theorem endpointPowerTaper_continuous (n : ℕ) : Continuous (endpointPowerTaper n) := by
  unfold endpointPowerTaper
  fun_prop

private theorem endpointPowerTaper_even (n : ℕ) (s : ℝ) :
    endpointPowerTaper n (-s)=endpointPowerTaper n s := by
  simp only [endpointPowerTaper,mul_neg,pow_mul,neg_sq]

private theorem endpointPowerTaper_nonneg (n : ℕ) (s : ℝ) :
    0 ≤ endpointPowerTaper n s := le_max_left _ _

private theorem endpointPowerTaper_le_one (n : ℕ) (s : ℝ) :
    endpointPowerTaper n s ≤ 1 := by
  apply max_le (by norm_num)
  rw [pow_mul]
  exact sub_le_self _ (pow_nonneg (sq_nonneg _) _)

private theorem endpointPowerTaper_eq_sub (n : ℕ) {s : ℝ} (hs : s ∈ Icc (-(1/2):ℝ) (1/2)) :
    endpointPowerTaper n s = 1-(2*s)^(2*(n+1)) := by
  unfold endpointPowerTaper
  apply max_eq_right
  apply sub_nonneg.mpr
  rw [pow_mul]
  apply pow_le_one₀ (sq_nonneg _)
  have hs' : |2*s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hs' 2

@[simp] theorem endpointPowerTaper_left (n : ℕ) : endpointPowerTaper n (-(1/2):ℝ) = 0 := by
  rw [endpointPowerTaper_even]
  simp [endpointPowerTaper]

@[simp] theorem endpointPowerTaper_right (n : ℕ) : endpointPowerTaper n (1/2:ℝ) = 0 := by
  simp [endpointPowerTaper]

def endpointReciprocal (ε δ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  endpointPowerTaper n s/trialConductivity ε δ s

def endpointResistance (ε δ : ℝ) (n : ℕ) : ℝ :=
  ∫ s in (-(1/2):ℝ)..1/2, endpointReciprocal ε δ n s

private theorem endpointReciprocal_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ) (n : ℕ) :
    Continuous (endpointReciprocal ε δ n) :=
  (endpointPowerTaper_continuous n).div (trialConductivity_continuous ε δ)
    fun t => (trialConductivity_pos hα t).ne'

private theorem endpointReciprocal_nonneg {ε δ : ℝ} (hα : 0 < alpha ε δ) (n : ℕ) (t : ℝ) :
    0 ≤ endpointReciprocal ε δ n t :=
  div_nonneg (endpointPowerTaper_nonneg n t) (trialConductivity_pos hα t).le

private theorem endpointReciprocal_le {ε δ : ℝ} (hα : 0 < alpha ε δ) (n : ℕ) (t : ℝ) :
    endpointReciprocal ε δ n t ≤ (trialConductivity ε δ t)⁻¹ := by
  rw [← one_div]
  exact div_le_div_of_nonneg_right (endpointPowerTaper_le_one n t)
    (trialConductivity_pos hα t).le

private theorem endpointReciprocal_even (ε δ : ℝ) (n : ℕ) (t : ℝ) :
    endpointReciprocal ε δ n (-t) = endpointReciprocal ε δ n t := by
  simp only [endpointReciprocal,endpointPowerTaper_even,trialConductivity,mul_neg,Real.sin_neg,neg_sq]

private theorem endpointPower_integral (n : ℕ) :
    (∫ s in (-(1/2):ℝ)..1/2, (2*s)^(2*(n+1))) = (2*(n:ℝ)+3)⁻¹ := by
  let P (s : ℝ) := s^(2*(n+1))
  change (∫ s in (-(1/2):ℝ)..1/2, P (2*s)) = _
  rw [intervalIntegral.integral_comp_mul_left P (by norm_num : (2:ℝ) ≠ 0)]
  rw [show 2*(-(1/2:ℝ)) = -1 by norm_num,show 2*(1/2:ℝ)=1 by norm_num]
  unfold P
  rw [integral_pow]
  have hn : (-(1:ℝ))^(2*(n+1)+1) = -1 := by
    simp only [pow_add,pow_mul,neg_sq,one_pow,pow_one,mul_neg,mul_one]
  simp only [smul_eq_mul,hn,one_pow,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one]
  ring

theorem endpointResistance_le {ε δ : ℝ} (hα : 0 < alpha ε δ) (n : ℕ) :
    endpointResistance ε δ n ≤ trialResistance ε δ := by
  rw [← trialConductivity_resistance hα]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((endpointReciprocal_continuous hα n).intervalIntegrable _ _)
    (((trialConductivity_continuous ε δ).inv₀
      (fun t => (trialConductivity_pos hα t).ne')).intervalIntegrable _ _)
  exact fun t _ => endpointReciprocal_le hα n t

/-- The resistance lost by enforcing zero endpoint slopes is controlled
explicitly by one monomial integral. -/
theorem endpointResistance_loss_le {ε δ : ℝ} (hα : 0 < alpha ε δ) (n : ℕ) :
    trialResistance ε δ-endpointResistance ε δ n ≤ (alpha ε δ*(2*(n:ℝ)+3))⁻¹ := by
  let d := trialConductivity ε δ
  let P (s : ℝ) := (2*s)^(2*(n+1))
  have hc : Continuous (fun t => (trialConductivity ε δ t)⁻¹) :=
    (trialConductivity_continuous ε δ).inv₀
      (fun t => (trialConductivity_pos hα t).ne')
  have ht := endpointReciprocal_continuous hα n
  have hP : Continuous P := by unfold P; fun_prop
  rw [← trialConductivity_resistance hα,endpointResistance,
    ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (ht.intervalIntegrable _ _)]
  calc
    _ ≤ ∫ s in (-(1/2):ℝ)..1/2, (alpha ε δ)⁻¹*P s := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((hc.sub ht).intervalIntegrable _ _) ((continuous_const.mul hP).intervalIntegrable _ _)
      intro s hs
      have hd : alpha ε δ ≤ d s :=
        le_add_of_nonneg_right (mul_nonneg general_upperCoefficient_pos.le (sq_nonneg _))
      have he : (d s)⁻¹-endpointReciprocal ε δ n s = (d s)⁻¹*P s := by
        unfold endpointReciprocal
        rw [endpointPowerTaper_eq_sub n hs]
        change (d s)⁻¹-(1-P s)/d s = _
        rw [div_eq_mul_inv]
        ring
      have hp : 0 ≤ P s := by unfold P; rw [pow_mul]; positivity
      exact he.le.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hα hd) hp)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      unfold P
      rw [endpointPower_integral,mul_inv_rev,mul_comm]

/-- An arbitrarily small prescribed tolerance is achieved by a finite
polynomial exponent. -/
theorem exists_endpointResistance_close {ε δ e : ℝ} (hα : 0 < alpha ε δ) (he : 0 < e) :
    ∃ n : ℕ, trialResistance ε δ-e < endpointResistance ε δ n ∧
      endpointResistance ε δ n ≤ trialResistance ε δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (alpha ε δ*e)⁻¹
  have hαe := mul_pos hα he
  have hden : 0 < alpha ε δ*(2*(n:ℝ)+3) := by positivity
  have hex : (alpha ε δ*(2*(n:ℝ)+3))⁻¹ < e := by
    rw [inv_lt_comm₀ hden he,mul_comm (alpha ε δ)]
    apply (div_lt_iff₀ hα).mp
    rw [div_eq_mul_inv,← mul_inv_rev]
    have hn₀ : 0 ≤ (n:ℝ) := by positivity
    linarith only [hn,hn₀]
  refine ⟨n,?_,endpointResistance_le hα n⟩
  linarith only [(endpointResistance_loss_le hα n).trans_lt hex]

/-- The source tail bound at an arbitrary positive interior cutoff width. -/
def generalTrialTail (η R : ℝ) : ℝ := Real.sqrt 2*(4*upperCoefficient*η*R)⁻¹

def generalTrialNorm (η R : ℝ) : ℝ := (1-2*η)*(1-generalTrialTail η R)^2

def generalTrialUpper (η R : ℝ) : ℝ := 8/(R*generalTrialNorm η R)

theorem generalTrialNorm_pos {η R : ℝ} (hη' : η < 1/2)
    (hTail : generalTrialTail η R < 1) : 0 < generalTrialNorm η R :=
  mul_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hTail))

theorem generalTrialNorm_le_one {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    (hTail : generalTrialTail η R < 1) : generalTrialNorm η R ≤ 1 := by
  have hc := general_upperCoefficient_pos
  have ht : 0 ≤ generalTrialTail η R := by unfold generalTrialTail; positivity
  have hs : (1-generalTrialTail η R)^2 ≤ 1 :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hTail.le) (by linarith : 1-generalTrialTail η R ≤ 1) 2).trans_eq
      (one_pow 2)
  unfold generalTrialNorm
  simpa only [one_mul] using
    mul_le_mul (show 1-2*η ≤ 1 by linarith) hs (sq_nonneg _)
      (show (0:ℝ) ≤ 1 by norm_num)

private theorem generalTrialTail_continuousAt {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    ContinuousAt (generalTrialTail η) R := by
  have hc : 0 < upperCoefficient := general_upperCoefficient_pos
  have hi : Continuous (fun x : ℝ => 4*upperCoefficient*η*x) := by fun_prop
  unfold generalTrialTail
  exact continuousAt_const.mul (hi.continuousAt.inv₀ (by positivity))

/-- Every strict separation computed with the unmodified resistance passes
the same numerical test for a sufficiently high endpoint taper. -/
theorem exists_endpointTaper_strictThreshold {ε δ η B : ℝ}
    (hα : 0 < alpha ε δ) (hη : 0 < η) (hη' : η < 1/2)
    (hTail : generalTrialTail η (trialResistance ε δ) < 1)
    (hSep : generalTrialUpper η (trialResistance ε δ) < B) :
    ∃ n : ℕ, 0 < endpointResistance ε δ n ∧
      generalTrialTail η (endpointResistance ε δ n) < 1 ∧
      generalTrialUpper η (endpointResistance ε δ n) < B := by
  let R := trialResistance ε δ
  have hc := general_upperCoefficient_pos
  have hR : 0 < R := by unfold R trialResistance trialConductance; positivity
  have ht := generalTrialTail_continuousAt hη hR
  have hN : 0 < generalTrialNorm η R := generalTrialNorm_pos hη' hTail
  have hu : ContinuousAt (generalTrialUpper η) R := by
    unfold generalTrialUpper generalTrialNorm
    exact continuousAt_const.div
      (continuousAt_id.mul (continuousAt_const.mul ((continuousAt_const.sub ht).pow 2)))
      (mul_ne_zero hR.ne' hN.ne')
  have hnear : {x : ℝ | 0 < x ∧ generalTrialTail η x < 1 ∧ generalTrialUpper η x < B} ∈ 𝓝 R :=
    (continuousAt_const.eventually_lt continuousAt_id hR).and
      ((ht.eventually_lt continuousAt_const hTail).and (hu.eventually_lt continuousAt_const hSep))
  obtain ⟨e,he,hE⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨n,hn,hn'⟩ := exists_endpointResistance_close hα he
  refine ⟨n,hE ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hn'),neg_sub]
  linarith only [hn]

/-- The resistance-minimizing profile after inserting the endpoint taper. -/
def endpointRamp (ε δ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (∫ t in (-(1/2):ℝ)..s, endpointReciprocal ε δ n t)/endpointResistance ε δ n

def endpointRampSlope (ε δ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  endpointReciprocal ε δ n s/endpointResistance ε δ n

theorem endpointRamp_hasDerivAt {ε δ : ℝ} (hα : 0 < alpha ε δ) (n : ℕ) (s : ℝ) :
    HasDerivAt (endpointRamp ε δ n) (endpointRampSlope ε δ n s) s := by
  have hc := endpointReciprocal_continuous hα n
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := volume) (-(1/2:ℝ)) s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact h.div_const _

private theorem endpointRamp_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ) (n : ℕ) :
    Continuous (endpointRamp ε δ n) :=
  continuous_iff_continuousAt.mpr fun t => (endpointRamp_hasDerivAt hα n t).continuousAt

private theorem endpointRampSlope_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ) (n : ℕ) :
    Continuous (endpointRampSlope ε δ n) :=
  (endpointReciprocal_continuous hα n).div_const _

@[simp] theorem endpointRamp_left (ε δ : ℝ) (n : ℕ) : endpointRamp ε δ n (-(1/2):ℝ) = 0 := by
  simp [endpointRamp]

theorem endpointRamp_right {ε δ : ℝ} {n : ℕ} (hR : 0 < endpointResistance ε δ n) :
    endpointRamp ε δ n (1/2:ℝ) = 1 :=
  div_self hR.ne'

@[simp] theorem endpointRampSlope_left (ε δ : ℝ) (n : ℕ) :
    endpointRampSlope ε δ n (-(1/2):ℝ) = 0 := by
  rw [endpointRampSlope,endpointReciprocal,endpointPowerTaper_left,zero_div,zero_div]

@[simp] theorem endpointRampSlope_right (ε δ : ℝ) (n : ℕ) :
    endpointRampSlope ε δ n (1/2:ℝ) = 0 := by
  rw [endpointRampSlope,endpointReciprocal,endpointPowerTaper_right,zero_div,zero_div]

private theorem one_sub_endpointRamp {ε δ s : ℝ} (hα : 0 < alpha ε δ) {n : ℕ}
    (hR : 0 < endpointResistance ε δ n) :
    1-endpointRamp ε δ n s =
      (∫ t in s..(1/2:ℝ), endpointReciprocal ε δ n t)/endpointResistance ε δ n := by
  have hc := endpointReciprocal_continuous hα n
  have hadd := integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-(1/2:ℝ)) s) (hc.intervalIntegrable s (1/2:ℝ))
  change (∫ t in (-(1/2):ℝ)..s, endpointReciprocal ε δ n t) + _ = endpointResistance ε δ n at hadd
  unfold endpointRamp
  apply (eq_div_iff hR.ne').mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
  linarith only [hadd]

theorem endpointRampSlope_weighted_energy {ε δ : ℝ} (hα : 0 < alpha ε δ) {n : ℕ}
    (hR : 0 < endpointResistance ε δ n) :
    (∫ s in (-(1/2):ℝ)..1/2, trialConductivity ε δ s*(endpointRampSlope ε δ n s)^2) ≤
      (endpointResistance ε δ n)⁻¹ := by
  let R := endpointResistance ε δ n
  let E (s : ℝ) := trialConductivity ε δ s*(endpointRampSlope ε δ n s)^2
  let G (s : ℝ) := endpointReciprocal ε δ n s*(R⁻¹)^2
  have hE : Continuous E :=
    (trialConductivity_continuous ε δ).mul ((endpointRampSlope_continuous hα n).pow 2)
  have hG : Continuous G := (endpointReciprocal_continuous hα n).mul continuous_const
  have h (s : ℝ) : E s = endpointPowerTaper n s*G s := by
    unfold E G R endpointRampSlope endpointReciprocal
    field_simp [(trialConductivity_pos hα s).ne',hR.ne']
  calc
    _ ≤ ∫ s in (-(1/2):ℝ)..1/2, G s :=
      intervalIntegral.integral_mono_on (by norm_num) (hE.intervalIntegrable _ _)
        (hG.intervalIntegrable _ _) fun s _ => by
          rw [h s]
          exact mul_le_of_le_one_left (mul_nonneg (endpointReciprocal_nonneg hα n s) (sq_nonneg _))
            (endpointPowerTaper_le_one n s)
    _ = _ := by
      rw [show G = fun s => endpointReciprocal ε δ n s*(R⁻¹)^2 by rfl,
        intervalIntegral.integral_mul_const]
      change R*(R⁻¹)^2 = R⁻¹
      field_simp [show R ≠ 0 from hR.ne']

private theorem general_sine_shortCell_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    2*t ≤ Real.sin (Real.pi*t) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht)
    (show Real.pi*t ≤ Real.pi/2 by nlinarith only [Real.pi_pos,ht'])
  have he : 2/Real.pi*(Real.pi*t)=2*t := by field_simp [Real.pi_ne_zero]
  rwa [he] at h

private theorem endpoint_tail_integral_le {ε δ s η : ℝ} (hα : 0 < alpha ε δ)
    (hη : 0 < η) (hs : η ≤ s) (hhalf : s ≤ 1/2) (n : ℕ) :
    (∫ t in s..(1/2:ℝ), endpointReciprocal ε δ n t) ≤ (4*upperCoefficient*η)⁻¹ := by
  have hp : 0 < s := hη.trans_le hs
  have hc := general_upperCoefficient_pos
  have hpoint (t : ℝ) (ht : t ∈ Icc s (1/2:ℝ)) :
      endpointReciprocal ε δ n t ≤ (4*upperCoefficient)⁻¹ * t ^ (-2:ℤ) := by
    have ht₀ := hp.trans_le ht.1
    have hsin := general_sine_shortCell_lower ht₀.le ht.2
    have hsq : (2*t)^2 ≤ Real.sin (Real.pi*t)^2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).mpr hsin
    have hd : 4*upperCoefficient*t^2 ≤ trialConductivity ε δ t := by
      have hm := mul_le_mul_of_nonneg_left hsq hc.le
      unfold trialConductivity
      nlinarith only [hm,hα]
    calc
      _ ≤ (trialConductivity ε δ t)⁻¹ := endpointReciprocal_le hα n t
      _ ≤ (4*upperCoefficient*t^2)⁻¹ := inv_anti₀ (by positivity) hd
      _ = _ := by simp [zpow_neg,mul_inv_rev,mul_comm,mul_left_comm]
  have hzero : (0:ℝ) ∉ uIcc s (1/2) := by
    rw [uIcc_of_le hhalf]
    exact fun ht => hp.not_ge ht.1
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-2:ℤ)) volume s (1/2) :=
    ((continuousOn_zpow₀ (-2 : ℤ)).mono (fun _ hx => ne_of_mem_of_not_mem hx hzero)).intervalIntegrable
  calc
    _ ≤ ∫ t in s..(1/2:ℝ), (4*upperCoefficient)⁻¹*t ^ (-2:ℤ) :=
      intervalIntegral.integral_mono_on hhalf ((endpointReciprocal_continuous hα n).intervalIntegrable _ _)
        (hint.const_mul _) hpoint
    _ = (4*upperCoefficient)⁻¹*(s⁻¹-2) := by
      rw [intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by norm_num,hzero⟩)]
      congr 1
      norm_num [zpow_neg]
      ring
    _ ≤ _ := by
      calc
        _ ≤ (4*upperCoefficient)⁻¹*η⁻¹ :=
          mul_le_mul_of_nonneg_left ((sub_le_self _ (by norm_num)).trans (inv_anti₀ hη hs)) (by positivity)
        _ = _ := by rw [mul_inv_rev (4*upperCoefficient) η,mul_comm η⁻¹]

private theorem endpointRamp_right_tail {ε δ s η : ℝ} (hα : 0 < alpha ε δ)
    (hη : 0 < η) {n : ℕ} (hR : 0 < endpointResistance ε δ n)
    (hs : η ≤ s) (hhalf : s ≤ 1/2) :
    1-endpointRamp ε δ n s ≤ generalTrialTail η (endpointResistance ε δ n) := by
  rw [one_sub_endpointRamp hα hR,generalTrialTail]
  have ht := div_le_div_of_nonneg_right (endpoint_tail_integral_le hα hη hs hhalf n) hR.le
  have hc : 0 < upperCoefficient := general_upperCoefficient_pos
  have hm : (4*upperCoefficient*η)⁻¹/endpointResistance ε δ n =
      (4*upperCoefficient*η*endpointResistance ε δ n)⁻¹ := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hm] at ht
  exact ht.trans (le_mul_of_one_le_left (by positivity)
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)))

private theorem endpointRamp_left_tail {ε δ s η : ℝ} (hα : 0 < alpha ε δ)
    (hη : 0 < η) {n : ℕ} (hR : 0 < endpointResistance ε δ n)
    (hs : s ≤ -η) (hhalf : -(1/2:ℝ) ≤ s) :
    endpointRamp ε δ n s ≤ generalTrialTail η (endpointResistance ε δ n) := by
  have he : (∫ t in (-(1/2):ℝ)..s, endpointReciprocal ε δ n t) =
      ∫ t in -s..(1/2:ℝ), endpointReciprocal ε δ n t := by
    calc
      _ = ∫ t in (-(1/2):ℝ)..s, endpointReciprocal ε δ n (-t) :=
        intervalIntegral.integral_congr fun t _ => (endpointReciprocal_even ε δ n t).symm
      _ = _ := by rw [intervalIntegral.integral_comp_neg,neg_neg]
  unfold endpointRamp
  rw [he,← one_sub_endpointRamp hα hR]
  exact endpointRamp_right_tail hα hη hR (by linarith) (by linarith)

/-- The paired short-cell mass integrand. -/
def endpointNormProfile (ε δ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (1-endpointRamp ε δ n s)^2+(endpointRamp ε δ n s)^2

theorem endpointNormProfile_integral {ε δ η : ℝ} (hα : 0 < alpha ε δ)
    (hη : 0 < η) (hη' : η < 1/2) {n : ℕ} (hR : 0 < endpointResistance ε δ n)
    (ht : generalTrialTail η (endpointResistance ε δ n) ≤ 1) :
    generalTrialNorm η (endpointResistance ε δ n) ≤
      ∫ s in (-(1/2):ℝ)..1/2, endpointNormProfile ε δ n s := by
  let T := generalTrialTail η (endpointResistance ε δ n)
  let B := (1-T)^2
  have hc : Continuous (endpointNormProfile ε δ n) := by
    unfold endpointNormProfile
    exact ((continuous_const.sub (endpointRamp_continuous hα n)).pow 2).add
      ((endpointRamp_continuous hα n).pow 2)
  have hl := hc.intervalIntegrable (μ := volume) (-(1/2):ℝ) (-η)
  have hm := hc.intervalIntegrable (μ := volume) (-η) η
  have hr := hc.intervalIntegrable (μ := volume) η (1/2)
  have hleft : (1/2-η)*B ≤ ∫ s in (-(1/2):ℝ)..(-η), endpointNormProfile ε δ n s := by
    have hh := intervalIntegral.integral_mono_on (by linarith : -(1/2:ℝ) ≤ -η)
      intervalIntegrable_const hl (f := fun _ => B) (g := endpointNormProfile ε δ n) (fun s hs => by
        have hb : 1-T ≤ 1-endpointRamp ε δ n s :=
          sub_le_sub_left (endpointRamp_left_tail hα hη hR hs.2 hs.1) 1
        have hnon : 0 ≤ 1-T := sub_nonneg.mpr ht
        exact (pow_le_pow_left₀ hnon hb 2).trans (le_add_of_nonneg_right (sq_nonneg _)))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,neg_add_eq_sub] using hh
  have hright : (1/2-η)*B ≤ ∫ s in η..(1/2:ℝ), endpointNormProfile ε δ n s := by
    have hh := intervalIntegral.integral_mono_on hη'.le intervalIntegrable_const hr
      (f := fun _ => B) (g := endpointNormProfile ε δ n) (fun s hs => by
        have hh := endpointRamp_right_tail hα hη hR hs.1 hs.2
        have hb : 1-T ≤ endpointRamp ε δ n s := by change 1-endpointRamp ε δ n s ≤ T at hh; linarith only [hh]
        have hnon : 0 ≤ 1-T := sub_nonneg.mpr ht
        exact (pow_le_pow_left₀ hnon hb 2).trans (le_add_of_nonneg_left (sq_nonneg _)))
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  have hmid : 0 ≤ ∫ s in -η..η, endpointNormProfile ε δ n s :=
    integral_nonneg_of_forall (by linarith) fun s => add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← integral_add_adjacent_intervals (hl.trans hm) hr,← integral_add_adjacent_intervals hl hm]
  change (1-2*η)*B ≤ _
  nlinarith only [hleft,hright,hmid]

private theorem join_hasDerivAt (f g df dg : ℝ → ℂ) (b : ℝ)
    (hF : f b=g b) (hD : df b=dg b)
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t) (t : ℝ) :
    HasDerivAt (fun s => if s ≤ b then f s else g s) (if t ≤ b then df t else dg t) t := by
  rcases lt_trichotomy t b with ht|he|ht
  · rw [ite_eq_left ht.le]
    apply (hf t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    exact ite_eq_left hs.le
  · subst t
    rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (fun s => if s ≤ b then f s else g s) (df b) (Iic b) b :=
      (hf b).hasDerivWithinAt.congr_of_mem (fun _ hs => ite_eq_left hs) self_mem_Iic
    have hr : HasDerivWithinAt (fun s => if s ≤ b then f s else g s) (df b) (Ici b) b := by
      rw [hD]
      refine (hg b).hasDerivWithinAt.congr_of_mem (fun s hs => ?_) self_mem_Ici
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with h|h
      · subst s
        simpa only [ite_eq_left le_rfl] using hF
      · exact ite_eq_right h.not_ge
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := b)]
    exact hl.union hr
  · rw [ite_eq_right ht.not_ge]
    apply (hg t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact ite_eq_right hs.not_ge

private theorem join_continuous (f g : ℝ → ℂ) (b : ℝ) (hF : f b=g b)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s => if s ≤ b then f s else g s) := by
  have hl : ContinuousOn (fun s => if s ≤ b then f s else g s) (Iic b) :=
    hf.continuousOn.congr fun _ hs => ite_eq_left hs
  have hr : ContinuousOn (fun s => if s ≤ b then f s else g s) (Ici b) := by
    apply hg.continuousOn.congr
    intro s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with h|h
    · subst s
      simpa only [ite_eq_left le_rfl] using hF
    · exact ite_eq_right h.not_ge
  rw [← continuousOn_univ,← Iic_union_Ici (a := b)]
  exact hl.union_of_isClosed hr isClosed_Iic isClosed_Ici

private def endpointChord (ε δ : ℝ) (n : ℕ) (v w : ℂ) (d t : ℝ) : ℂ :=
  v+(endpointRamp ε δ n (2*t-d) : ℂ)*(w-v)

private def endpointChordSlope (ε δ : ℝ) (n : ℕ) (v w : ℂ) (d t : ℝ) : ℂ :=
  ((2*endpointRampSlope ε δ n (2*t-d) : ℝ) : ℂ)*(w-v)

private theorem endpointChord_hasDerivAt {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (n : ℕ) (v w : ℂ) (d t : ℝ) :
    HasDerivAt (endpointChord ε δ n v w d) (endpointChordSlope ε δ n v w d t) t := by
  have h : HasDerivAt (fun s : ℝ => 2*s-d) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2:ℝ)).sub_const d
  have h' := (endpointRamp_hasDerivAt hα n (2*t-d)).comp t h
  have h'' := (h'.ofReal_comp.mul_const (w-v)).const_add v
  change HasDerivAt (fun s => v+(endpointRamp ε δ n (2*s-d) : ℂ)*(w-v)) _ t
  simpa only [Function.comp_def,endpointChordSlope,mul_comm (endpointRampSlope ε δ n (2*t-d))] using h''

private def endpointPairValue (ε δ : ℝ) (n : ℕ) (z : Fin 2 → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1/4 then endpointChord ε δ n (z 0) (z 1) 0 t
  else endpointChord ε δ n (z 1) (-z 0) 1 t

private def endpointPairSlope (ε δ : ℝ) (n : ℕ) (z : Fin 2 → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1/4 then endpointChordSlope ε δ n (z 0) (z 1) 0 t
  else endpointChordSlope ε δ n (z 1) (-z 0) 1 t

private theorem endpointChord_seam {ε δ : ℝ} {n : ℕ} (hR : 0 < endpointResistance ε δ n)
    (z : Fin 2 → ℂ) :
    endpointChord ε δ n (z 0) (z 1) 0 (1/4) =
      endpointChord ε δ n (z 1) (-z 0) 1 (1/4) := by
  rw [endpointChord,endpointChord,show 2*(1/4:ℝ)-0=1/2 by norm_num,
    show 2*(1/4:ℝ)-1= -(1/2) by norm_num,endpointRamp_right hR,endpointRamp_left]
  simp

private theorem endpointChordSlope_seam (ε δ : ℝ) (n : ℕ) (z : Fin 2 → ℂ) :
    endpointChordSlope ε δ n (z 0) (z 1) 0 (1/4) =
      endpointChordSlope ε δ n (z 1) (-z 0) 1 (1/4) := by
  rw [endpointChordSlope,endpointChordSlope,show 2*(1/4:ℝ)-0=1/2 by norm_num,
    show 2*(1/4:ℝ)-1= -(1/2) by norm_num,endpointRampSlope_right,endpointRampSlope_left]
  simp

private theorem endpointPairValue_right {ε δ : ℝ} {n : ℕ} (hR : 0 < endpointResistance ε δ n)
    (z : Fin 2 → ℂ) {t : ℝ} (ht : 1/4 ≤ t) :
    endpointPairValue ε δ n z t = endpointChord ε δ n (z 1) (-z 0) 1 t := by
  rcases eq_or_lt_of_le ht with h|h
  · subst t
    simpa only [endpointPairValue,ite_eq_left le_rfl] using endpointChord_seam hR z
  · exact ite_eq_right h.not_ge

private theorem endpointPairSlope_right (ε δ : ℝ) (n : ℕ) (z : Fin 2 → ℂ)
    {t : ℝ} (ht : 1/4 ≤ t) :
    endpointPairSlope ε δ n z t = endpointChordSlope ε δ n (z 1) (-z 0) 1 t := by
  rcases eq_or_lt_of_le ht with h|h
  · subst t
    simpa only [endpointPairSlope,ite_eq_left le_rfl] using endpointChordSlope_seam ε δ n z
  · exact ite_eq_right h.not_ge

private theorem endpointPairValue_hasDerivAt {ε δ : ℝ} (hα : 0 < alpha ε δ)
    {n : ℕ} (hR : 0 < endpointResistance ε δ n) (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (endpointPairValue ε δ n z) (endpointPairSlope ε δ n z t) t :=
  join_hasDerivAt _ _ _ _ (1/4) (endpointChord_seam hR z) (endpointChordSlope_seam ε δ n z)
    (endpointChord_hasDerivAt hα n _ _ _) (endpointChord_hasDerivAt hα n _ _ _) t

private theorem endpointPairValue_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ)
    {n : ℕ} (hR : 0 < endpointResistance ε δ n) (z : Fin 2 → ℂ) :
    Continuous (endpointPairValue ε δ n z) :=
  continuous_iff_continuousAt.mpr fun t => (endpointPairValue_hasDerivAt hα hR z t).continuousAt

private theorem endpointPairSlope_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (n : ℕ) (z : Fin 2 → ℂ) : Continuous (endpointPairSlope ε δ n z) := by
  have hs := endpointRampSlope_continuous hα n
  apply join_continuous _ _ (1/4) (endpointChordSlope_seam ε δ n z)
  · unfold endpointChordSlope
    fun_prop
  · unfold endpointChordSlope
    fun_prop

/-- The matched physical antiperiodic trial built from a short-cell ramp. -/
def endpointTrialProfile {ε δ : ℝ} (hα : 0 < alpha ε δ) {n : ℕ}
    (hR : 0 < endpointResistance ε δ n) (z : Fin 2 → ℂ) :
    AntiperiodicProfile (-(1/4)) where
  F := endpointPairValue ε δ n z
  D := endpointPairSlope ε δ n z
  continuousOn_F := (endpointPairValue_continuous hα hR z).continuousOn
  continuousOn_D := (endpointPairSlope_continuous hα n z).continuousOn
  derivative t _ := (endpointPairValue_hasDerivAt hα hR z t).hasDerivWithinAt
  value_end := by
    rw [endpointPairValue_right hR z (by norm_num),endpointPairValue,ite_eq_left (by norm_num)]
    rw [endpointChord,endpointChord,show 2*(-(1/4:ℝ)+1)-1=1/2 by norm_num,
      show 2*(-(1/4):ℝ)-0= -(1/2) by norm_num,endpointRamp_right hR,endpointRamp_left]
    simp
  derivative_end := by
    rw [endpointPairSlope_right ε δ n z (by norm_num),endpointPairSlope,ite_eq_left (by norm_num)]
    rw [endpointChordSlope,endpointChordSlope,show 2*(-(1/4:ℝ)+1)-1=1/2 by norm_num,
      show 2*(-(1/4):ℝ)-0= -(1/2) by norm_num,endpointRampSlope_right,endpointRampSlope_left]
    simp

private theorem endpointSlope_pair_norm (r : ℝ) (v w : ℂ) :
    ‖((2*r : ℝ):ℂ)*(w-v)‖^2+‖((2*r : ℝ):ℂ)*(-v-w)‖^2 =
      8*r^2*(‖v‖^2+‖w‖^2) := by
  rw [norm_sq_ofReal_mul,norm_sq_ofReal_mul,← mul_add,difference_pair]
  ring

theorem endpointTrialProfile_mass {ε δ η : ℝ} (hα : 0 < alpha ε δ) {n : ℕ}
    (hR : 0 < endpointResistance ε δ n) (hη : 0 < η) (hη' : η < 1/2)
    (ht : generalTrialTail η (endpointResistance ε δ n) ≤ 1) (z : Fin 2 → ℂ) :
    (1/2)*generalTrialNorm η (endpointResistance ε δ n)*(‖z 0‖^2+‖z 1‖^2) ≤
      ∫ t in (-(1/4):ℝ)..(-(1/4)+1), ‖(endpointTrialProfile hα hR z).F t‖^2 := by
  let g (s : ℝ) := ‖z 0+(endpointRamp ε δ n s:ℂ)*(z 1-z 0)‖^2
  let h (s : ℝ) := ‖z 1+(endpointRamp ε δ n s:ℂ)*(-z 0-z 1)‖^2
  have hc := endpointRamp_continuous hα n
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have hf : Continuous (fun t => ‖endpointPairValue ε δ n z t‖^2) :=
    (endpointPairValue_continuous hα hR z).norm.pow 2
  have hjoin := paired_trial_integral _ g h hf hg hh
    (fun t hs => by rw [endpointPairValue,ite_eq_left hs.2]; simp [endpointChord,g])
    (fun t hs => by rw [endpointPairValue_right hR z hs.1]; rfl)
  change _ ≤ ∫ t in (-(1/4):ℝ)..(-(1/4)+1), ‖endpointPairValue ε δ n z t‖^2
  rw [show (-(1/4):ℝ)+1=3/4 by norm_num,hjoin]
  have he : (∫ s in (-(1/2):ℝ)..1/2, g s+h s) =
      (∫ s in (-(1/2):ℝ)..1/2, endpointNormProfile ε δ n s)*(‖z 0‖^2+‖z 1‖^2) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun s _ => chord_pair _ _ _
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (endpointNormProfile_integral hα hη hη' hR ht) (by positivity))
    (by norm_num)

theorem endpointTrialProfile_energy {ε δ : ℝ} (hα : 0 < alpha ε δ) {n : ℕ}
    (hR : 0 < endpointResistance ε δ n) (z : Fin 2 → ℂ) :
    (∫ t in (-(1/4):ℝ)..(-(1/4)+1),
      trialConductivity ε δ (2*t)*‖(endpointTrialProfile hα hR z).D t‖^2) ≤
      (4/endpointResistance ε δ n)*(‖z 0‖^2+‖z 1‖^2) := by
  let g (s : ℝ) := trialConductivity ε δ s*‖((2*endpointRampSlope ε δ n s:ℝ):ℂ)*(z 1-z 0)‖^2
  let h (s : ℝ) := trialConductivity ε δ s*‖((2*endpointRampSlope ε δ n s:ℝ):ℂ)*(-z 0-z 1)‖^2
  let E (s : ℝ) := trialConductivity ε δ s*(endpointRampSlope ε δ n s)^2
  have hc := trialConductivity_continuous ε δ
  have hs := endpointRampSlope_continuous hα n
  have hD := endpointPairSlope_continuous hα n z
  have hf : Continuous (fun t : ℝ => trialConductivity ε δ (2*t)*‖endpointPairSlope ε δ n z t‖^2) := by
    fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have he := paired_trial_integral _ g h hf hg hh
    (fun t ht => by rw [endpointPairSlope,ite_eq_left ht.2]; simp [endpointChordSlope,g])
    (fun t ht => by
      rw [endpointPairSlope_right ε δ n z ht.1]
      simp only [endpointChordSlope,h,← trialConductivity_sub_one])
  change (∫ t in (-(1/4):ℝ)..(-(1/4)+1),
    trialConductivity ε δ (2*t)*‖endpointPairSlope ε δ n z t‖^2) ≤ _
  rw [show (-(1/4):ℝ)+1=3/4 by norm_num,he]
  have hpair : (∫ s in (-(1/2):ℝ)..1/2, g s+h s) =
      (∫ s in (-(1/2):ℝ)..1/2, E s)*(8*(‖z 0‖^2+‖z 1‖^2)) := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [g,h,E]
    rw [← mul_add,endpointSlope_pair_norm]
    ring
  rw [hpair]
  calc
    _ ≤ (1/2)*((endpointResistance ε δ n)⁻¹*(8*(‖z 0‖^2+‖z 1‖^2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (endpointRampSlope_weighted_energy hα hR) (by positivity)) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]; ring

private def endpointTrialMap {ε δ : ℝ} (hα : 0 < alpha ε δ) {n : ℕ}
    (hR : 0 < endpointResistance ε δ n) : (Fin 2 → ℂ) →ₗ[ℂ] formGraph 0 :=
  AntiperiodicProfile.linearChart (endpointTrialProfile hα hR)
    (fun v w t _ => by
      simp only [endpointTrialProfile,endpointPairValue]
      split_ifs <;> simp only [endpointChord,Pi.add_apply] <;> ring)
    (fun c v t _ => by
      simp only [endpointTrialProfile,endpointPairValue]
      split_ifs <;> simp only [endpointChord,Pi.smul_apply,smul_eq_mul] <;> ring)

private theorem endpointTrialMap_fibreChart {ε δ : ℝ} (hα : 0 < alpha ε δ) {n : ℕ}
    (hR : 0 < endpointResistance ε δ n) (z : Fin 2 → ℂ) :
    fibreChart (halfPeriodPhase 1) (endpointTrialMap hα hR z) =
      (endpointTrialProfile hα hR z).formVector :=
  (endpointTrialProfile hα hR z).fibreChart_chartGraph

/-- A strict source trial threshold with the unmodified resistance yields
an actual two-dimensional trial space at the antiperiodic phase. -/
theorem exists_physicalTrial_of_strictThreshold (A : Field) (hA : BoundedField A)
    {ε δ η B : ℝ}
    (havg : ∀ t ∈ Icc (-(1/4):ℝ) (-(1/4)+1),
      AntiperiodicProfile.transverseAxialAverage A (t : UnitAddCircle) ≤
        trialConductivity ε δ (2*t))
    (hα : 0 < alpha ε δ) (hη : 0 < η) (hη' : η < 1/2)
    (hTail : generalTrialTail η (trialResistance ε δ) < 1)
    (hSep : generalTrialUpper η (trialResistance ε δ) < B) :
    ∃ U < B, ∃ J : (Fin 2 → ℂ) →ₗ[ℂ] formGraph 0, Function.Injective J ∧
      ∀ z : Fin 2 → ℂ, let u := fibreChart (halfPeriodPhase 1) (J z)
        (weakForm A u u).re ≤ U*‖u.val‖^2 := by
  obtain ⟨n,hR,ht,hu⟩ := exists_endpointTaper_strictThreshold hα hη hη' hTail hSep
  let R := endpointResistance ε δ n
  let N := generalTrialNorm η R
  let U := generalTrialUpper η R
  let J := endpointTrialMap hα hR
  have hN : 0 < N := generalTrialNorm_pos hη' ht
  have hU : 0 < U := div_pos (by norm_num) (mul_pos hR hN)
  have hmass (z : Fin 2 → ℂ) :
      (1/2)*N*(‖z 0‖^2+‖z 1‖^2) ≤ ‖(fibreChart (halfPeriodPhase 1) (J z)).val‖^2 := by
    rw [endpointTrialMap_fibreChart hα hR,(endpointTrialProfile hα hR z).formVector_mass]
    exact endpointTrialProfile_mass hα hR hη hη' ht.le z
  have hJ : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro z hz
    have hm := hmass z
    rw [hz,chart_value,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hm
    have hs : ‖z 0‖^2+‖z 1‖^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hm (mul_pos (by norm_num : 0 < (1/2:ℝ)) hN)
    have hz₀ : z 0 = 0 := by
      by_contra h
      linarith only [hs,sq_pos_of_pos (norm_pos_iff.mpr h),sq_nonneg (‖z 1‖)]
    have hz₁ : z 1 = 0 := by
      by_contra h
      linarith only [hs,sq_nonneg (‖z 0‖),sq_pos_of_pos (norm_pos_iff.mpr h)]
    funext i
    fin_cases i
    · exact hz₀
    · exact hz₁
  refine ⟨U,hu,J,hJ,fun z => ?_⟩
  have hc : Continuous (fun t : ℝ => trialConductivity ε δ (2*t)) :=
    (trialConductivity_continuous ε δ).comp (by fun_prop)
  let p := endpointTrialProfile hα hR z
  have he := (p.formVector_weakForm_le A hA _ hc.continuousOn havg).trans
    (endpointTrialProfile_energy hα hR z)
  change (weakForm A (fibreChart (halfPeriodPhase 1) (J z)) (fibreChart (halfPeriodPhase 1) (J z))).re ≤ _
  calc
    _ ≤ (4/R)*(‖z 0‖^2+‖z 1‖^2) := by rw [endpointTrialMap_fibreChart hα hR]; exact he
    _ = U*((1/2)*N*(‖z 0‖^2+‖z 1‖^2)) := by
      change (4/R)*(‖z 0‖^2+‖z 1‖^2) =
        (8/(R*N))*((1/2)*N*(‖z 0‖^2+‖z 1‖^2))
      field_simp [hR.ne',hN.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmass z) hU.le

/-- The two phases have disjoint spectra below the cut when the unmodified
source trial bound, at any admissible cutoff width, lies below the periodic gap. -/
theorem comparison_phases_disjoint_of_general_trial (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (havg : ∀ t ∈ Icc (-(1/4):ℝ) (-(1/4)+1),
      AntiperiodicProfile.transverseAxialAverage A (t : UnitAddCircle) ≤ trialConductivity ε δ (2*t))
    (hη : 0 < η) (hη' : η < 1/2)
    (hTail : generalTrialTail η (trialResistance ε δ) < 1)
    (hSep : generalTrialUpper η (trialResistance ε δ) <
      min (periodicLower ε δ) (Real.pi^2/4)) :
    ∀ E ∈ Ico 0 (Real.pi^2/4), ¬ (Present A 0 E ∧ Present A (halfPeriodPhase 1) E) := by
  have hα : 0 < alpha ε δ := add_pos_of_pos_of_nonneg hε hδ
  have hR : 0 < trialResistance ε δ := by
    have hc := general_upperCoefficient_pos
    unfold trialResistance trialConductance
    positivity
  have hδ₁ : δ < 1 := delta_lt_one_of_trial_window hε.le
    (generalTrialNorm_pos hη' hTail) (generalTrialNorm_le_one hη hR hTail)
    (hSep.trans_le (min_le_right _ _))
  obtain ⟨U,hU,J,hJ,hJform⟩ :=
    exists_physicalTrial_of_strictThreshold A hA havg hα hη hη' hTail hSep
  exact comparison_phases_disjoint_of_material_and_trials A hA hsym ha hell
    hε hδ hδ₁ hcmp hU J hJ hJform

/-- Class 540 with its general strict source trial criterion, including the
positive tail parenthesis. The trial uses the exact closed resistance `R`. -/
theorem noFlatOn_of_general_trial (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (havg : ∀ t ∈ Icc (-(1/4):ℝ) (-(1/4)+1),
      AntiperiodicProfile.transverseAxialAverage A (t : UnitAddCircle) ≤ trialConductivity ε δ (2*t))
    (hη : 0 < η) (hη' : η < 1/2)
    (hTail : generalTrialTail η (trialResistance ε δ) < 1)
    (hSep : generalTrialUpper η (trialResistance ε δ) <
      min (periodicLower ε δ) (Real.pi^2/4)) : NoFlatOn A (Ico 0 (Real.pi^2/4)) := by
  intro E hE
  by_cases hper : Present A 0 E
  · exact ⟨halfPeriodPhase 1, fun hanti =>
      comparison_phases_disjoint_of_general_trial A hA hsym ha hell hε hδ hcmp havg
        hη hη' hTail hSep E hE ⟨hper,hanti⟩⟩
  · exact ⟨0,hper⟩

/-- An exact strictly larger admissible parameter triple than the fixed
rectangle `δ ≤ 4ε/25`, with all comparisons in the reals. -/
theorem generalTrial_strict_enlargement_example :
    let ε : ℝ := 1/(10:ℝ)^12
    let δ : ℝ := (17/100)*ε
    let η : ℝ := 1/1000
    4*ε/25 < δ ∧
      generalTrialTail η (trialResistance ε δ) < 1 ∧
      generalTrialUpper η (trialResistance ε δ) <
        min (periodicLower ε δ) (Real.pi^2/4) := by
  let ε : ℝ := 1/(10:ℝ)^12
  let δ : ℝ := (17/100)*ε
  let η : ℝ := 1/1000
  let Q := trialConductance ε δ
  let R := trialResistance ε δ
  let I := periodicResistance ε δ
  let T := generalTrialTail η R
  let N := generalTrialNorm η R
  change 4*ε/25 < δ ∧ T < 1 ∧ generalTrialUpper η R < min (periodicLower ε δ) (Real.pi^2/4)
  have hε : 0 < ε := by norm_num [ε]
  have hδ : 0 ≤ δ := by norm_num [δ,ε]
  have hQpos : 0 < Q := by norm_num [Q,trialConductance,upperCoefficient,alpha,δ,ε]
  have hQ : Q < 104/(10:ℝ)^8 := by
    have hs : alpha ε δ*(upperCoefficient+alpha ε δ) < (104/(10:ℝ)^8)^2 := by
      norm_num [upperCoefficient,alpha,δ,ε]
    exact (Real.sqrt_lt_sqrt (by norm_num [upperCoefficient,alpha,δ,ε]) hs).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hR : 0 < R := inv_pos.mpr hQpos
  have hs2 : Real.sqrt (2:ℝ) ≤ 71/50 := by
    exact (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ (71/50)^2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hTbound : T < 1/2400 := by
    have hTeq : T = Real.sqrt 2*Q/(4*upperCoefficient*η) := by
      change Real.sqrt 2*(4*upperCoefficient*η*Q⁻¹)⁻¹ = _
      simp only [mul_inv_rev,inv_inv,div_eq_mul_inv]
      ring
    rw [hTeq]
    apply (div_lt_iff₀ (by norm_num [upperCoefficient,η])).mpr
    calc
      _ ≤ (71/50:ℝ)*(104/(10:ℝ)^8) :=
        mul_le_mul hs2 hQ.le hQpos.le (by norm_num)
      _ < _ := by norm_num [upperCoefficient,η]
  have hT : T < 1 := hTbound.trans (by norm_num)
  have hN : (997/1000:ℝ) < N := by
    have hs : (1-(1/2400:ℝ))^2 < (1-T)^2 :=
      pow_lt_pow_left₀ (by linarith only [hTbound]) (by norm_num) (by decide : (2:ℕ) ≠ 0)
    exact (by norm_num [η] :
      (997/1000:ℝ) < (1-2*η)*(1-(1/2400:ℝ))^2).trans
        (mul_lt_mul_of_pos_left hs (by norm_num [η]))
  have hNpos : 0 < N := (by norm_num : (0:ℝ) < 997/1000).trans hN
  have hRatio : I*Q/2 < 997/1000 := by
    let D := Real.sqrt (1+2*ε+2*Real.sqrt (ε*alpha ε δ))
    have hD : 1 ≤ D :=
      (show Real.sqrt (1:ℝ) ≤ D from Real.sqrt_le_sqrt (by
        linarith only [hε,Real.sqrt_nonneg (ε*alpha ε δ)])).trans_eq' Real.sqrt_one
    have hcs : Real.sqrt (upperCoefficient+alpha ε δ) < 9575/10000 :=
      (Real.sqrt_lt_sqrt (by norm_num [upperCoefficient,alpha,δ,ε])
        (by norm_num [upperCoefficient,alpha,δ,ε] :
          upperCoefficient+alpha ε δ < (9575/10000 : ℝ)^2)).trans_eq
          (Real.sqrt_sq (by norm_num))
    have has : Real.sqrt (alpha ε δ/ε) < 1082/1000 :=
      (Real.sqrt_lt_sqrt (by norm_num [alpha,δ,ε])
        (by norm_num [alpha,δ,ε] : alpha ε δ/ε < (1082/1000 : ℝ)^2)).trans_eq
          (Real.sqrt_sq (by norm_num))
    change periodicResistance ε δ*trialConductance ε δ/2 < _
    rw [periodic_trial_resistance_ratio hε hδ]
    change Real.sqrt (upperCoefficient+alpha ε δ)*(1+Real.sqrt (alpha ε δ/ε))/(2*D) < _
    apply (div_lt_iff₀ (by linarith only [hD])).mpr
    calc
      _ ≤ (9575/10000 : ℝ)*(1+1082/1000) :=
        mul_le_mul hcs.le (add_le_add le_rfl has.le) (by positivity) (by norm_num)
      _ < (997/1000 : ℝ)*2 := by norm_num
      _ ≤ _ := by linarith only [hD]
  have hI : 0 < I := by
    change 0 < ((Real.sqrt ε)⁻¹+(Real.sqrt (ε+δ))⁻¹)/
      Real.sqrt (1+2*ε+2*Real.sqrt (ε*(ε+δ)))
    positivity
  have hU : generalTrialUpper η R = 8*Q/N := by
    change 8/(Q⁻¹*N)=8*Q/N
    field_simp [hQpos.ne',hNpos.ne']
  refine ⟨by norm_num [δ,ε],hT,?_⟩
  apply lt_min
  · rw [hU]
    change 8*Q/N < 16/I
    apply (div_lt_div_iff₀ hNpos hI).mpr
    nlinarith only [hRatio.trans hN]
  · rw [hU]
    have h1 : 8*Q/N < 1 := (div_lt_one hNpos).mpr (by linarith only [hQ,hN])
    exact h1.trans (by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)])

/-- The original mixed family satisfies the enlarged material window at
`δ = 0.17 ε`, including the full rank-one coupling. -/
theorem originalMixedField_noFlatOn_at_enlargement {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    let ε : ℝ := 1/(10:ℝ)^12
    let δ := (17/100)*ε
    NoFlatOn (originalRankOneMixedField ε δ γ) (Ico 0 (Real.pi^2/4)) := by
  intro ε δ
  have hε : 0 < ε := by norm_num [ε]
  have hδ : 0 ≤ δ := by norm_num [ε,δ]
  obtain ⟨_,hTail,hSep⟩ := generalTrial_strict_enlargement_example
  exact noFlatOn_of_general_trial _ (originalRankOneMixedField_bounded hε hδ hγ)
    (originalRankOneMixedField_symmetric ε δ γ) hε (originalRankOneMixedField_elliptic hδ)
    hε hδ (originalRankOneMixedField_lower hε.le)
    (fun t _ => originalRankOneMixedField_axialAverage_le hδ hγ hγ₁ t)
    (η := 1/1000) (by norm_num) (by norm_num) hTail hSep

end PeriodicAcoustic.Class540
