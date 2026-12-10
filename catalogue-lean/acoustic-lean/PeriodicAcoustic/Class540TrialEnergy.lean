import PeriodicAcoustic.Class540TrialProfile

/-! The weighted energy and paired mass of the tapered short-cell trial. -/

noncomputable section

open Filter MeasureTheory Set intervalIntegral

namespace PeriodicAcoustic.Class540

open TaperedTrial

theorem taperedRamp_hasDerivAt {ε δ : ℝ} (hα : 0 < alpha ε δ) (s : ℝ) :
    HasDerivAt (taperedRamp ε δ) (taperedRampSlope ε δ s) s := by
  have hc := taperedReciprocal_continuous hα
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := volume) (-(1/2:ℝ)) s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact h.div_const _

theorem taperedRamp_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ) : Continuous (taperedRamp ε δ) :=
  continuous_iff_continuousAt.mpr fun s => (taperedRamp_hasDerivAt hα s).continuousAt

theorem taperedRampSlope_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ) : Continuous (taperedRampSlope ε δ) :=
  (taperedReciprocal_continuous hα).div_const _

@[simp] theorem taperedRamp_left (ε δ : ℝ) : taperedRamp ε δ (-(1/2):ℝ) = 0 := by
  simp [taperedRamp]

theorem taperedRamp_right {ε δ : ℝ} (hR : 0 < taperedResistance ε δ) : taperedRamp ε δ (1/2:ℝ) = 1 := by
  exact div_self hR.ne'

@[simp] theorem taperedRampSlope_left (ε δ : ℝ) : taperedRampSlope ε δ (-(1/2):ℝ) = 0 := by
  simp only [taperedRampSlope,taperedReciprocal,trialTaper,mul_neg,Real.cos_neg,mul_one_div,
    Real.cos_pi_div_two,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]

@[simp] theorem taperedRampSlope_right (ε δ : ℝ) : taperedRampSlope ε δ (1/2:ℝ) = 0 := by
  simp only [taperedRampSlope,taperedReciprocal,trialTaper,mul_one_div,Real.cos_pi_div_two,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]

private theorem taperedRamp_nonneg {ε δ s : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (hs : -(1/2:ℝ) ≤ s) : 0 ≤ taperedRamp ε δ s :=
  div_nonneg (integral_nonneg_of_forall hs (taperedReciprocal_nonneg hα)) hR.le

private theorem one_sub_taperedRamp {ε δ s : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) : 1-taperedRamp ε δ s =
      (∫ t in s..(1/2:ℝ), taperedReciprocal ε δ t)/taperedResistance ε δ := by
  have hc := taperedReciprocal_continuous hα
  have hadd := integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-(1/2:ℝ)) s) (hc.intervalIntegrable s (1/2:ℝ))
  change (∫ t in (-(1/2):ℝ)..s, taperedReciprocal ε δ t) + _ = taperedResistance ε δ at hadd
  unfold taperedRamp
  apply (eq_div_iff hR.ne').mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
  linarith only [hadd]

private theorem taperedRamp_le_one {ε δ s : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (hs : s ≤ (1/2:ℝ)) : taperedRamp ε δ s ≤ 1 := by
  apply sub_nonneg.mp
  rw [one_sub_taperedRamp hα hR]
  exact div_nonneg (integral_nonneg_of_forall hs (taperedReciprocal_nonneg hα)) hR.le

theorem taperedRampSlope_weighted_energy {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) :
    (∫ t in (-(1/2):ℝ)..1/2, trialConductivity ε δ t*(taperedRampSlope ε δ t)^2) ≤
      (taperedResistance ε δ)⁻¹ := by
  have hrec := taperedReciprocal_continuous hα
  have hi (t : ℝ) : trialConductivity ε δ t*(taperedRampSlope ε δ t)^2 ≤
      taperedReciprocal ε δ t*((taperedResistance ε δ)⁻¹)^2 := by
    have hd := trialConductivity_pos hα t
    have ht : trialTaper t ≤ 1 := by
      unfold trialTaper
      nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*t),sq_nonneg (Real.sin (Real.pi*t))]
    have he : trialConductivity ε δ t*(taperedRampSlope ε δ t)^2 =
        trialTaper t*(taperedReciprocal ε δ t*((taperedResistance ε δ)⁻¹)^2) := by
      unfold taperedRampSlope taperedReciprocal
      field_simp [hd.ne',hR.ne']
    rw [he]
    exact mul_le_of_le_one_left (mul_nonneg (taperedReciprocal_nonneg hα t) (by positivity)) ht
  calc
    _ ≤ ∫ t in (-(1/2):ℝ)..1/2, taperedReciprocal ε δ t*((taperedResistance ε δ)⁻¹)^2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (((trialConductivity_continuous ε δ).mul ((taperedRampSlope_continuous hα).pow 2)).intervalIntegrable _ _)
        ((hrec.mul continuous_const).intervalIntegrable _ _)
      exact fun t _ => hi t
    _ = _ := by
      rw [intervalIntegral.integral_mul_const]
      change taperedResistance ε δ*((taperedResistance ε δ)⁻¹)^2 = _
      field_simp [hR.ne']

private theorem sine_short_cell_lower {t : ℝ} (ht : 0 ≤ t) (hhalf : t ≤ 1/2) :
    2*t ≤ Real.sin (Real.pi*t) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht)
    (show Real.pi*t ≤ Real.pi/2 by nlinarith only [Real.pi_pos,hhalf])
  have he : 2/Real.pi*(Real.pi*t) = 2*t := by field_simp [Real.pi_ne_zero]
  rwa [he] at h

private theorem trial_tail_integral_upper {ε δ s : ℝ} (hα : 0 < alpha ε δ)
    (hs : width ≤ s) (hhalf : s ≤ 1/2) :
    (∫ t in s..(1/2:ℝ), taperedReciprocal ε δ t) ≤ (4*upperCoefficient*width)⁻¹ := by
  have hw : 0 < width := by norm_num [width]
  have hp : 0 < s := hw.trans_le hs
  have hc : 0 < upperCoefficient := by norm_num [upperCoefficient]
  have hpoint (t : ℝ) (ht : t ∈ Icc s (1/2:ℝ)) :
      taperedReciprocal ε δ t ≤ (4*upperCoefficient)⁻¹ * t ^ (-2:ℤ) := by
    have ht₀ := hp.trans_le ht.1
    have hsin := sine_short_cell_lower ht₀.le ht.2
    have hsq : (2*t)^2 ≤ Real.sin (Real.pi*t)^2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).mpr hsin
    have hd : 4*upperCoefficient*t^2 ≤ trialConductivity ε δ t := by
      have hm := mul_le_mul_of_nonneg_left hsq hc.le
      unfold trialConductivity
      nlinarith only [hm,hα]
    have hcos : trialTaper t ≤ 1 := by
      unfold trialTaper
      nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*t),sq_nonneg (Real.sin (Real.pi*t))]
    calc
      _ ≤ (trialConductivity ε δ t)⁻¹ := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right hcos (trialConductivity_pos hα t).le
      _ ≤ (4*upperCoefficient*t^2)⁻¹ := inv_anti₀ (by positivity) hd
      _ = _ := by simp [zpow_neg,mul_inv_rev,mul_comm,mul_left_comm]
  have hzero : (0:ℝ) ∉ uIcc s (1/2) := by
    rw [uIcc_of_le hhalf]
    exact fun ht => hp.not_ge ht.1
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-2:ℤ)) volume s (1/2) :=
    ((continuousOn_zpow₀ (-2 : ℤ)).mono (fun _ hx => ne_of_mem_of_not_mem hx hzero)).intervalIntegrable
  calc
    _ ≤ ∫ t in s..(1/2:ℝ), (4*upperCoefficient)⁻¹*t ^ (-2:ℤ) :=
      intervalIntegral.integral_mono_on hhalf ((taperedReciprocal_continuous hα).intervalIntegrable _ _)
        (hint.const_mul _) hpoint
    _ = (4*upperCoefficient)⁻¹*(s⁻¹-2) := by
      rw [intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by norm_num,hzero⟩)]
      congr 1
      norm_num [zpow_neg]
      ring
    _ ≤ _ := by
      calc
        _ ≤ (4*upperCoefficient)⁻¹*width⁻¹ :=
          mul_le_mul_of_nonneg_left ((sub_le_self _ (by norm_num)).trans (inv_anti₀ hw hs)) (by positivity)
        _ = _ := by rw [mul_inv_rev (4*upperCoefficient) width,mul_comm width⁻¹]

theorem taperedRamp_right_tail {ε δ s : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (hs : width ≤ s) (hhalf : s ≤ 1/2) :
    1-taperedRamp ε δ s ≤ tail ε δ := by
  rw [one_sub_taperedRamp hα hR,tail]
  have h := div_le_div_of_nonneg_right (trial_tail_integral_upper hα hs hhalf) hR.le
  simpa only [mul_inv_rev,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

theorem taperedRamp_left_tail {ε δ s : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (hs : s ≤ -width) (hhalf : -(1/2:ℝ) ≤ s) :
    taperedRamp ε δ s ≤ tail ε δ := by
  have he : (∫ t in (-(1/2):ℝ)..s, taperedReciprocal ε δ t) =
      ∫ t in -s..(1/2:ℝ), taperedReciprocal ε δ t := by
    calc
      _ = ∫ t in (-(1/2):ℝ)..s, taperedReciprocal ε δ (-t) :=
        intervalIntegral.integral_congr fun t _ => (taperedReciprocal_even ε δ t).symm
      _ = _ := by rw [intervalIntegral.integral_comp_neg,neg_neg]
  unfold taperedRamp
  rw [he,← one_sub_taperedRamp hα hR]
  exact taperedRamp_right_tail hα hR (by linarith) (by linarith)

/-- The two real hat amplitudes preserve this sum of squares on the
pair of short cells, which is stronger than estimating one complex
chord through the triangle inequality. -/
def taperedNormProfile (ε δ s : ℝ) : ℝ := (1-taperedRamp ε δ s)^2+(taperedRamp ε δ s)^2

theorem taperedNormProfile_integral {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (ht : tail ε δ ≤ 1) :
    massBound ε δ ≤ ∫ s in (-(1/2):ℝ)..1/2, taperedNormProfile ε δ s := by
  have hw : 0 < width := by norm_num [width]
  have hw' : width < 1/2 := by norm_num [width]
  have hcont : Continuous (taperedNormProfile ε δ) := by
    unfold taperedNormProfile
    exact ((continuous_const.sub (taperedRamp_continuous hα)).pow 2).add ((taperedRamp_continuous hα).pow 2)
  have hl := hcont.intervalIntegrable (μ := volume) (-(1/2):ℝ) (-width)
  have hm := hcont.intervalIntegrable (μ := volume) (-width) width
  have hr := hcont.intervalIntegrable (μ := volume) width (1/2)
  let B := (1-tail ε δ)^2
  have hleft : (1/2-width)*B ≤ ∫ s in (-(1/2):ℝ)..(-width), taperedNormProfile ε δ s := by
    have h1 : -(1/2:ℝ) ≤ -width := by linarith
    have hh := intervalIntegral.integral_mono_on h1 intervalIntegrable_const hl
      (f := fun _ => B) (g := taperedNormProfile ε δ) (fun s hs => by
        have ht' := taperedRamp_left_tail hα hR hs.2 hs.1
        have hsq := (sq_le_sq₀ (by linarith : 0 ≤ 1-tail ε δ) (by linarith : 0 ≤ 1-taperedRamp ε δ s)).mpr
          (show 1-tail ε δ ≤ 1-taperedRamp ε δ s by linarith)
        unfold B taperedNormProfile
        linarith only [hsq,sq_nonneg (taperedRamp ε δ s)])
    simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,neg_add_eq_sub] using hh
  have hright : (1/2-width)*B ≤ ∫ s in width..(1/2:ℝ), taperedNormProfile ε δ s := by
    have hh := intervalIntegral.integral_mono_on hw'.le intervalIntegrable_const hr
      (f := fun _ => B) (g := taperedNormProfile ε δ) (fun s hs => by
        have ht' := taperedRamp_right_tail hα hR hs.1 hs.2
        have hsq := (sq_le_sq₀ (by linarith : 0 ≤ 1-tail ε δ) (by linarith : 0 ≤ taperedRamp ε δ s)).mpr
          (show 1-tail ε δ ≤ taperedRamp ε δ s by linarith)
        unfold B taperedNormProfile
        linarith only [hsq,sq_nonneg (1-taperedRamp ε δ s)])
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  have hmid : 0 ≤ ∫ s in -width..width, taperedNormProfile ε δ s :=
    integral_nonneg_of_forall (by linarith) fun _ => by unfold taperedNormProfile; positivity
  rw [← integral_add_adjacent_intervals (hl.trans hm) hr,← integral_add_adjacent_intervals hl hm]
  change (1-2*width)*B ≤ _
  nlinarith only [hleft,hright,hmid]

end PeriodicAcoustic.Class540
