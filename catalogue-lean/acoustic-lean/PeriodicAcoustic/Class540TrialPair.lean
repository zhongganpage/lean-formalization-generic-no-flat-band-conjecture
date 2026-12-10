import PeriodicAcoustic.Class540TrialEnergy

/-! Two antiperiodic trial amplitudes on the physical coordinate interval. -/

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace PeriodicAcoustic.Class540

private def leftValue (ε δ : ℝ) (z : Fin 2 → ℂ) (t : ℝ) : ℂ :=
  z 0 + (taperedRamp ε δ (2*t) : ℂ)*(z 1-z 0)

private def rightValue (ε δ : ℝ) (z : Fin 2 → ℂ) (t : ℝ) : ℂ :=
  z 1 + (taperedRamp ε δ (2*t-1) : ℂ)*(-z 0-z 1)

private def leftSlope (ε δ : ℝ) (z : Fin 2 → ℂ) (t : ℝ) : ℂ :=
  ((2*taperedRampSlope ε δ (2*t) : ℝ) : ℂ)*(z 1-z 0)

private def rightSlope (ε δ : ℝ) (z : Fin 2 → ℂ) (t : ℝ) : ℂ :=
  ((2*taperedRampSlope ε δ (2*t-1) : ℝ) : ℂ)*(-z 0-z 1)

/-- The chart starts at the midpoint of a short cell. Its seam at (1/4)
has vanishing derivative on both sides. -/
def antiperiodicTrialValue (ε δ : ℝ) (z : Fin 2 → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1/4 then leftValue ε δ z t else rightValue ε δ z t

def antiperiodicTrialSlope (ε δ : ℝ) (z : Fin 2 → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1/4 then leftSlope ε δ z t else rightSlope ε δ z t

private theorem trialValue_seam {ε δ : ℝ} (hR : 0 < taperedResistance ε δ) (z : Fin 2 → ℂ) :
    leftValue ε δ z (1/4) = rightValue ε δ z (1/4) := by
  have h₁ : 2*(1/4:ℝ) = 1/2 := by norm_num
  have h₂ : 2*(1/4:ℝ)-1 = -(1/2) := by norm_num
  rw [leftValue,rightValue,h₂,h₁,taperedRamp_right hR,taperedRamp_left]
  simp

private theorem trialSlope_seam (ε δ : ℝ) (z : Fin 2 → ℂ) :
    leftSlope ε δ z (1/4) = rightSlope ε δ z (1/4) := by
  have h₁ : 2*(1/4:ℝ) = 1/2 := by norm_num
  have h₂ : 2*(1/4:ℝ)-1 = -(1/2) := by norm_num
  rw [leftSlope,rightSlope,h₂,h₁,taperedRampSlope_right,taperedRampSlope_left]
  simp

private theorem antiperiodicTrialValue_right {ε δ : ℝ} (hR : 0 < taperedResistance ε δ)
    (z : Fin 2 → ℂ) {t : ℝ} (ht : 1/4 ≤ t) :
    antiperiodicTrialValue ε δ z t = rightValue ε δ z t := by
  rcases eq_or_lt_of_le ht with h|h
  · subst t
    simpa only [antiperiodicTrialValue,le_refl,ite_true] using trialValue_seam hR z
  · simp only [antiperiodicTrialValue,ite_eq_right (not_le.mpr h)]

private theorem antiperiodicTrialSlope_right (ε δ : ℝ) (z : Fin 2 → ℂ)
    {t : ℝ} (ht : 1/4 ≤ t) :
    antiperiodicTrialSlope ε δ z t = rightSlope ε δ z t := by
  rcases eq_or_lt_of_le ht with h|h
  · subst t
    simpa only [antiperiodicTrialSlope,le_refl,ite_true] using trialSlope_seam ε δ z
  · simp only [antiperiodicTrialSlope,ite_eq_right (not_le.mpr h)]

private theorem leftValue_hasDerivAt {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (z : Fin 2 → ℂ) (t : ℝ) : HasDerivAt (leftValue ε δ z) (leftSlope ε δ z t) t := by
  have h : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have hr := (taperedRamp_hasDerivAt hα (2*t)).comp t h
  have hd := (hr.ofReal_comp.mul_const (z 1-z 0)).const_add (z 0)
  change HasDerivAt (fun s : ℝ => z 0 + (taperedRamp ε δ (2*s) : ℂ)*(z 1-z 0)) _ t
  simpa only [Function.comp_def,leftSlope,mul_comm (taperedRampSlope ε δ (2*t))] using hd

private theorem rightValue_hasDerivAt {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (z : Fin 2 → ℂ) (t : ℝ) : HasDerivAt (rightValue ε δ z) (rightSlope ε δ z t) t := by
  have h : HasDerivAt (fun s : ℝ => 2*s-1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2:ℝ)).sub_const 1
  have hr := (taperedRamp_hasDerivAt hα (2*t-1)).comp t h
  have hd := (hr.ofReal_comp.mul_const (-z 0-z 1)).const_add (z 1)
  change HasDerivAt (fun s : ℝ => z 1 + (taperedRamp ε δ (2*s-1) : ℂ)*(-z 0-z 1)) _ t
  simpa only [Function.comp_def,rightSlope,mul_comm (taperedRampSlope ε δ (2*t-1))] using hd

theorem antiperiodicTrialValue_hasDerivAt {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (antiperiodicTrialValue ε δ z) (antiperiodicTrialSlope ε δ z t) t := by
  rcases lt_trichotomy t (1/4:ℝ) with ht|rfl|ht
  · rw [antiperiodicTrialSlope,ite_eq_left ht.le]
    apply (leftValue_hasDerivAt hα z t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp only [antiperiodicTrialValue,ite_eq_left (le_of_lt hs)]
  · rw [antiperiodicTrialSlope,ite_eq_left le_rfl]
    have hL : HasDerivWithinAt (antiperiodicTrialValue ε δ z) (leftSlope ε δ z (1/4))
        (Iic (1/4:ℝ)) (1/4) :=
      (leftValue_hasDerivAt hα z _).hasDerivWithinAt.congr_of_mem
        (fun _ hs => ite_eq_left hs) self_mem_Iic
    have hR' : HasDerivWithinAt (antiperiodicTrialValue ε δ z) (leftSlope ε δ z (1/4))
        (Ici (1/4:ℝ)) (1/4) := by
      rw [trialSlope_seam]
      exact (rightValue_hasDerivAt hα z _).hasDerivWithinAt.congr_of_mem
        (fun s hs => antiperiodicTrialValue_right hR z hs) self_mem_Ici
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := (1/4:ℝ))]
    exact hL.union hR'
  · rw [antiperiodicTrialSlope_right ε δ z ht.le]
    apply (rightValue_hasDerivAt hα z t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact antiperiodicTrialValue_right hR z (le_of_lt hs)

theorem antiperiodicTrialValue_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (z : Fin 2 → ℂ) :
    Continuous (antiperiodicTrialValue ε δ z) :=
  continuous_iff_continuousAt.mpr fun t => (antiperiodicTrialValue_hasDerivAt hα hR z t).continuousAt

theorem antiperiodicTrialSlope_continuous {ε δ : ℝ} (hα : 0 < alpha ε δ) (z : Fin 2 → ℂ) :
    Continuous (antiperiodicTrialSlope ε δ z) := by
  have hs := taperedRampSlope_continuous hα
  have hL : Continuous (leftSlope ε δ z) := by unfold leftSlope; fun_prop
  have hR : Continuous (rightSlope ε δ z) := by unfold rightSlope; fun_prop
  have hL' : ContinuousOn (antiperiodicTrialSlope ε δ z) (Iic (1/4:ℝ)) :=
    hL.continuousOn.congr fun _ ht => ite_eq_left ht
  have hR' : ContinuousOn (antiperiodicTrialSlope ε δ z) (Ici (1/4:ℝ)) :=
    hR.continuousOn.congr fun _ ht => antiperiodicTrialSlope_right ε δ z ht
  rw [← continuousOn_univ,← Iic_union_Ici (a := (1/4:ℝ))]
  exact hL'.union_of_isClosed hR' isClosed_Iic isClosed_Ici

theorem antiperiodicTrialValue_end {ε δ : ℝ} (hR : 0 < taperedResistance ε δ)
    (z : Fin 2 → ℂ) :
    antiperiodicTrialValue ε δ z (-(1/4)+1) = -antiperiodicTrialValue ε δ z (-(1/4)) := by
  rw [antiperiodicTrialValue_right hR z (by norm_num),antiperiodicTrialValue,ite_eq_left (by norm_num)]
  rw [rightValue,leftValue,show 2*(-(1/4:ℝ)+1)-1 = 1/2 by norm_num,
    show 2*(-(1/4):ℝ) = -(1/2) by norm_num,taperedRamp_right hR,taperedRamp_left]
  simp

theorem antiperiodicTrialSlope_end (ε δ : ℝ) (z : Fin 2 → ℂ) :
    antiperiodicTrialSlope ε δ z (-(1/4)+1) = -antiperiodicTrialSlope ε δ z (-(1/4)) := by
  rw [antiperiodicTrialSlope_right ε δ z (by norm_num),antiperiodicTrialSlope,ite_eq_left (by norm_num)]
  rw [rightSlope,leftSlope,show 2*(-(1/4:ℝ)+1)-1 = 1/2 by norm_num,
    show 2*(-(1/4):ℝ) = -(1/2) by norm_num,taperedRampSlope_right,taperedRampSlope_left]
  simp

theorem antiperiodicTrialValue_add (ε δ : ℝ) (z w : Fin 2 → ℂ) (t : ℝ) :
    antiperiodicTrialValue ε δ (z+w) t =
      antiperiodicTrialValue ε δ z t + antiperiodicTrialValue ε δ w t := by
  unfold antiperiodicTrialValue
  split_ifs <;> simp only [leftValue,rightValue,Pi.add_apply] <;> ring

theorem antiperiodicTrialValue_smul (ε δ : ℝ) (c : ℂ) (z : Fin 2 → ℂ) (t : ℝ) :
    antiperiodicTrialValue ε δ (c • z) t = c * antiperiodicTrialValue ε δ z t := by
  unfold antiperiodicTrialValue
  split_ifs <;> simp only [leftValue,rightValue,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Dilation carries the paired cell integral to the average of the two
short-cell integrands. -/
theorem paired_trial_integral (f g h : ℝ → ℝ) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h)
    (hL : ∀ t ∈ Icc (-(1/4):ℝ) (1/4), f t = g (2*t))
    (hR : ∀ t ∈ Icc (1/4:ℝ) (3/4), f t = h (2*t-1)) :
    (∫ t in (-(1/4):ℝ)..3/4, f t) =
      (1/2)*(∫ s in (-(1/2):ℝ)..1/2, g s+h s) := by
  have hl : (∫ t in (-(1/4):ℝ)..1/4, f t) =
      (1/2)*(∫ s in (-(1/2):ℝ)..1/2, g s) := by
    calc
      _ = ∫ t in (-(1/4):ℝ)..1/4, g (2*t) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num)]
        exact hL
      _ = _ := by rw [integral_comp_mul_left g (by norm_num : (2:ℝ) ≠ 0)]; norm_num [smul_eq_mul]
  have hr : (∫ t in (1/4:ℝ)..3/4, f t) =
      (1/2)*(∫ s in (-(1/2):ℝ)..1/2, h s) := by
    calc
      _ = ∫ t in (1/4:ℝ)..3/4, (fun s : ℝ => h (s-1)) (2*t) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num)]
        exact hR
      _ = _ := by
        rw [integral_comp_mul_left (fun s : ℝ => h (s-1)) (by norm_num : (2:ℝ) ≠ 0),
          intervalIntegral.integral_comp_sub_right]
        norm_num [smul_eq_mul]
  rw [← integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-(1/4):ℝ) (1/4)) (hf.intervalIntegrable (1/4) (3/4)),
    hl,hr,intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  ring

/-- The two antiperiodic chords have cancelling mixed terms in their squared mass. -/
theorem chord_pair (r : ℝ) (z w : ℂ) :
    ‖z+(r:ℂ)*(w-z)‖^2+‖w+(r:ℂ)*(-z-w)‖^2 =
      ((1-r)^2+r^2)*(‖z‖^2+‖w‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im]
  ring

theorem difference_pair (z w : ℂ) :
    ‖w-z‖^2+‖-z-w‖^2 = 2*(‖z‖^2+‖w‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im]
  ring

theorem antiperiodicTrial_mass_lower {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (ht : TaperedTrial.tail ε δ ≤ 1) (z : Fin 2 → ℂ) :
    (1/2)*TaperedTrial.massBound ε δ*(‖z 0‖^2+‖z 1‖^2) ≤
      ∫ t in (-(1/4):ℝ)..3/4, ‖antiperiodicTrialValue ε δ z t‖^2 := by
  let g (s : ℝ) := ‖z 0+(taperedRamp ε δ s:ℂ)*(z 1-z 0)‖^2
  let h (s : ℝ) := ‖z 1+(taperedRamp ε δ s:ℂ)*(-z 0-z 1)‖^2
  have hc := taperedRamp_continuous hα
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have he := paired_trial_integral (fun t => ‖antiperiodicTrialValue ε δ z t‖^2) g h
    ((antiperiodicTrialValue_continuous hα hR z).norm.pow 2) hg hh
    (fun t hs => by rw [antiperiodicTrialValue,ite_eq_left hs.2]; rfl)
    (fun t hs => by rw [antiperiodicTrialValue_right hR z hs.1]; rfl)
  rw [he]
  have hp : (∫ s in (-(1/2):ℝ)..1/2, g s+h s) =
      (∫ s in (-(1/2):ℝ)..1/2, taperedNormProfile ε δ s)*(‖z 0‖^2+‖z 1‖^2) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun s _ => chord_pair (taperedRamp ε δ s) (z 0) (z 1)
  rw [hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (taperedNormProfile_integral hα hR ht) (by positivity)) (by norm_num)

theorem trialConductivity_sub_one (ε δ s : ℝ) :
    trialConductivity ε δ s = trialConductivity ε δ (s-1) := by
  unfold trialConductivity
  rw [mul_sub,mul_one,Real.sin_sub_pi,neg_sq]

theorem norm_sq_ofReal_mul (r : ℝ) (z : ℂ) : ‖(r:ℂ)*z‖^2 = r^2*‖z‖^2 := by
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem antiperiodicTrial_energy_upper {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (z : Fin 2 → ℂ) :
    (∫ t in (-(1/4):ℝ)..3/4,
      trialConductivity ε δ (2*t)*‖antiperiodicTrialSlope ε δ z t‖^2) ≤
      (4/taperedResistance ε δ)*(‖z 0‖^2+‖z 1‖^2) := by
  let g (s : ℝ) := trialConductivity ε δ s*‖((2*taperedRampSlope ε δ s : ℝ):ℂ)*(z 1-z 0)‖^2
  let h (s : ℝ) := trialConductivity ε δ s*‖((2*taperedRampSlope ε δ s : ℝ):ℂ)*(-z 0-z 1)‖^2
  let w (s : ℝ) := trialConductivity ε δ s*(taperedRampSlope ε δ s)^2
  have hc := trialConductivity_continuous ε δ
  have hs := taperedRampSlope_continuous hα
  have hf : Continuous (fun t : ℝ =>
      trialConductivity ε δ (2*t)*‖antiperiodicTrialSlope ε δ z t‖^2) := by
    have hD := antiperiodicTrialSlope_continuous hα z
    fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have he := paired_trial_integral _ g h hf hg hh
    (fun t ht => by rw [antiperiodicTrialSlope,ite_eq_left ht.2]; rfl)
    (fun t ht => by
      rw [antiperiodicTrialSlope_right ε δ z ht.1,trialConductivity_sub_one ε δ (2*t)]
      rfl)
  rw [he]
  have hp : (∫ s in (-(1/2):ℝ)..1/2, g s+h s) =
      (∫ s in (-(1/2):ℝ)..1/2, w s)*(8*(‖z 0‖^2+‖z 1‖^2)) := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [g,h,w]
    rw [norm_sq_ofReal_mul,norm_sq_ofReal_mul]
    calc
      _ = trialConductivity ε δ s*(2*taperedRampSlope ε δ s)^2*
          (‖z 1-z 0‖^2+‖-z 0-z 1‖^2) := by ring
      _ = _ := by rw [difference_pair]; ring
  rw [hp]
  calc
    _ ≤ (1/2)*((taperedResistance ε δ)⁻¹*(8*(‖z 0‖^2+‖z 1‖^2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (taperedRampSlope_weighted_energy hα hR) (by positivity)) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]; ring

end PeriodicAcoustic.Class540
