import PeriodicAcoustic.Class540ExactResistances
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A cosine-squared taper gives the short-cell resistance trial zero
derivatives at the joins. Its paired mass estimate compensates for the
loss in resistance, so the original Class 540 upper bound still holds. -/

noncomputable section

open MeasureTheory Set intervalIntegral

namespace PeriodicAcoustic.Class540

/-- The taper is one at the conductivity minimum and zero at the two joins. -/
def trialTaper (t : ℝ) : ℝ := Real.cos (Real.pi*t)^2

def taperedReciprocal (ε δ t : ℝ) : ℝ := trialTaper t / trialConductivity ε δ t

def taperedResistance (ε δ : ℝ) : ℝ :=
  ∫ t in (-(1/2):ℝ)..1/2, taperedReciprocal ε δ t

def taperedRamp (ε δ s : ℝ) : ℝ :=
  (∫ t in (-(1/2):ℝ)..s, taperedReciprocal ε δ t) / taperedResistance ε δ

def taperedRampSlope (ε δ s : ℝ) : ℝ := taperedReciprocal ε δ s / taperedResistance ε δ

private theorem upperCoefficient_pos : 0 < upperCoefficient := by norm_num [upperCoefficient]

theorem trialConductivity_pos {ε δ : ℝ} (h : 0 < alpha ε δ) (t : ℝ) :
    0 < trialConductivity ε δ t := by
  unfold trialConductivity
  exact add_pos_of_pos_of_nonneg h (mul_nonneg upperCoefficient_pos.le (sq_nonneg _))

theorem trialConductivity_continuous (ε δ : ℝ) : Continuous (trialConductivity ε δ) := by
  unfold trialConductivity
  fun_prop

theorem taperedReciprocal_continuous {ε δ : ℝ} (h : 0 < alpha ε δ) :
    Continuous (taperedReciprocal ε δ) := by
  apply Continuous.div (by unfold trialTaper; fun_prop) (trialConductivity_continuous ε δ)
  exact fun t => (trialConductivity_pos h t).ne'

theorem taperedReciprocal_nonneg {ε δ : ℝ} (h : 0 < alpha ε δ) (t : ℝ) :
    0 ≤ taperedReciprocal ε δ t := div_nonneg (sq_nonneg _) (trialConductivity_pos h t).le

private theorem trialTaper_le_one (t : ℝ) : trialTaper t ≤ 1 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi*t)
  unfold trialTaper
  nlinarith only [h,sq_nonneg (Real.sin (Real.pi*t))]

theorem taperedReciprocal_even (ε δ t : ℝ) : taperedReciprocal ε δ (-t) = taperedReciprocal ε δ t := by
  simp [taperedReciprocal,trialTaper,trialConductivity,mul_neg]

private theorem trialConductance_positive {ε δ : ℝ} (h : 0 < alpha ε δ) : 0 < trialConductance ε δ := by
  unfold trialConductance
  exact Real.sqrt_pos.mpr (mul_pos h (add_pos upperCoefficient_pos h))

/-- The taper costs at most `1/c` in reciprocal integral. -/
theorem taperedResistance_exact {ε δ : ℝ} (hα : 0 < alpha ε δ) :
    taperedResistance ε δ = (1+alpha ε δ/upperCoefficient)*trialResistance ε δ - upperCoefficient⁻¹ := by
  have hd := trialConductivity_continuous ε δ |>.inv₀ (fun t => (trialConductivity_pos hα t).ne')
  have hi : IntervalIntegrable (fun t => (trialConductivity ε δ t)⁻¹) volume (-(1/2):ℝ) (1/2) :=
    hd.intervalIntegrable _ _
  have he (t : ℝ) : taperedReciprocal ε δ t =
      (1+alpha ε δ/upperCoefficient)*(trialConductivity ε δ t)⁻¹ - upperCoefficient⁻¹ := by
    have hp := (trialConductivity_pos hα t).ne'
    have hc := upperCoefficient_pos.ne'
    have hcos := Real.sin_sq_add_cos_sq (Real.pi*t)
    unfold taperedReciprocal trialTaper
    field_simp [hp,hc]
    unfold trialConductivity
    nlinarith only [congrArg (fun a => upperCoefficient*a) hcos]
  simp only [taperedResistance,he]
  rw [intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,trialConductivity_resistance hα,intervalIntegral.integral_const]
  ring

namespace TaperedTrial

def loss (ε δ : ℝ) : ℝ := trialConductance ε δ/upperCoefficient

def width : ℝ := 1/1000

def tail (ε δ : ℝ) : ℝ := (4*upperCoefficient*width*taperedResistance ε δ)⁻¹

def massBound (ε δ : ℝ) : ℝ := (1-2*width)*(1-tail ε δ)^2

theorem loss_nonneg {ε δ : ℝ} (hα : 0 < alpha ε δ) : 0 ≤ loss ε δ :=
  div_nonneg (trialConductance_positive hα).le upperCoefficient_pos.le

theorem loss_small {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) : loss ε δ < 1/10000 := by
  apply (div_lt_iff₀ upperCoefficient_pos).mpr
  exact (trialConductance_lt hε hεup hδ hδup).trans (by norm_num [upperCoefficient])

theorem lower_resistance {ε δ : ℝ} (hα : 0 < alpha ε δ) :
    trialResistance ε δ*(1-loss ε δ) ≤ taperedResistance ε δ := by
  rw [taperedResistance_exact hα]
  have hC := trialConductance_positive hα
  have hR : 0 < trialResistance ε δ := inv_pos.mpr hC
  have he : trialResistance ε δ*loss ε δ = upperCoefficient⁻¹ := by
    unfold trialResistance loss
    field_simp [hC.ne',upperCoefficient_pos.ne']
  rw [mul_sub,mul_one,he]
  nlinarith only [mul_nonneg (div_nonneg hα.le upperCoefficient_pos.le) hR.le]

theorem resistance_pos {ε δ : ℝ} (hα : 0 < alpha ε δ) (h : loss ε δ < 1) :
    0 < taperedResistance ε δ :=
  (mul_pos (inv_pos.mpr (trialConductance_positive hα)) (sub_pos.mpr h)).trans_le (lower_resistance hα)

theorem tail_bound {ε δ : ℝ} (hα : 0 < alpha ε δ) (h : loss ε δ < 1) :
    tail ε δ ≤ (loss ε δ/(4*width))/(1-loss ε δ) := by
  have hC := trialConductance_positive hα
  have hl : 0 < 1-loss ε δ := sub_pos.mpr h
  have hc : 0 < 4*upperCoefficient*width := by norm_num [width,upperCoefficient]
  have hR : 0 < trialResistance ε δ := inv_pos.mpr hC
  have hle := mul_le_mul_of_nonneg_left (lower_resistance hα) hc.le
  calc
    tail ε δ ≤ (4*upperCoefficient*width*(trialResistance ε δ*(1-loss ε δ)))⁻¹ :=
      inv_anti₀ (mul_pos hc (mul_pos hR hl)) hle
    _ = (loss ε δ/(4*width))/(1-loss ε δ) := by
      rw [trialResistance]
      simp only [loss]
      field_simp [hC.ne',hl.ne',upperCoefficient_pos.ne',show width ≠ 0 by norm_num [width]]

theorem tail_lt_one_of_parameters {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) : tail ε δ < 1 := by
  have hα : 0 < alpha ε δ := add_pos_of_pos_of_nonneg hε hδ
  have h := loss_small hε hεup hδ hδup
  refine (tail_bound hα (h.trans (by norm_num))).trans_lt ?_
  apply (div_lt_iff₀ (by linarith)).mpr
  norm_num [width]
  linarith

/-- The sharper paired mass controls the taper loss. The exact source
Rayleigh threshold remains available with these continuously glued trials. -/
theorem resistance_mul_mass_ge {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) :
    trialResistance ε δ*trialNormBound ε δ ≤ taperedResistance ε δ*massBound ε δ := by
  let τ := loss ε δ
  let κ := τ/(4*width)
  have hα : 0 < alpha ε δ := add_pos_of_pos_of_nonneg hε hδ
  have hτ : 0 ≤ τ := loss_nonneg hα
  have hτ' : τ < 1/10000 := loss_small hε hεup hδ hδup
  have hpos : 0 < 1-τ := by linarith
  have hκ : 0 ≤ κ := by unfold κ width; positivity
  have hκ' : κ < 1/40 := by unfold κ; norm_num [width]; linarith
  have ht : tail ε δ ≤ κ/(1-τ) := tail_bound hα (by linarith)
  have hs : 5/4 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
    have hp := Real.sqrt_nonneg 2
    nlinarith
  have hs' : Real.sqrt 2 ≤ 3/2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
    have hp := Real.sqrt_nonneg 2
    nlinarith
  have hc : Real.sqrt 2*κ ≤ (3/2)*κ := mul_le_mul_of_nonneg_right hs' hκ
  have hc₀ : 0 ≤ 1-Real.sqrt 2*κ := by linarith
  have hτκ : τ+κ ≤ Real.sqrt 2*κ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hκ)
    unfold κ width
    norm_num
    linarith
  have hmul : (1-τ)*tail ε δ ≤ κ := by
    simpa only [mul_comm] using (le_div_iff₀ hpos).mp ht
  have hsq : (1-Real.sqrt 2*κ)^2 ≤ ((1-τ)*(1-tail ε δ))^2 := by
    apply (sq_le_sq₀ hc₀ (by nlinarith only [hmul,hτκ,hc₀])).mpr
    nlinarith only [hmul,hτκ]
  have hbase : (1-τ)^2 ≤ 1-τ := by nlinarith only [mul_nonneg hτ hpos.le]
  have hprod : trialResistance ε δ*(1-τ)^2 ≤ taperedResistance ε δ := by
    exact (mul_le_mul_of_nonneg_left hbase (inv_pos.mpr (trialConductance_positive hα)).le).trans
      (lower_resistance hα)
  have hκdef : Real.sqrt 2*trialConductance ε δ/(4*upperCoefficient*width) = Real.sqrt 2*κ := by
    unfold κ τ loss
    field_simp [upperCoefficient_pos.ne',show width ≠ 0 by norm_num [width]]
  have hw : 0 ≤ 1-2*width := by norm_num [width]
  have hR : 0 ≤ trialResistance ε δ := (inv_pos.mpr (trialConductance_positive hα)).le
  calc
    _ = trialResistance ε δ*(1-2*width)*(1-Real.sqrt 2*κ)^2 := by
      unfold trialNormBound
      rw [← show width = (1/1000:ℝ) from rfl,hκdef]
      ring
    _ ≤ trialResistance ε δ*(1-2*width)*((1-τ)*(1-tail ε δ))^2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hR hw)
    _ = (trialResistance ε δ*(1-τ)^2)*((1-2*width)*(1-tail ε δ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (mul_nonneg hw (sq_nonneg _))

end TaperedTrial

end PeriodicAcoustic.Class540
