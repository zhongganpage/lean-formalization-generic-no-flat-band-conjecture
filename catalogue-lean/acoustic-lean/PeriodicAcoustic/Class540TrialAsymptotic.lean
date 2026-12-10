import PeriodicAcoustic.Class540GeneralTrial

/-! Small-depth limits of the Class 540 short-cell trial comparison. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Class540

/-- The cutoff width used in the fixed-ratio short-cell comparison. -/
def asymptoticTrialWidth (ε : ℝ) : ℝ := Real.sqrt (Real.sqrt ε)

theorem asymptoticTrialWidth_pos {ε : ℝ} (hε : 0 < ε) : 0 < asymptoticTrialWidth ε :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hε)

theorem asymptoticTrialWidth_tendsto_zero :
    Tendsto asymptoticTrialWidth (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Continuous asymptoticTrialWidth := Real.continuous_sqrt.comp Real.continuous_sqrt
  simpa only [asymptoticTrialWidth,Real.sqrt_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem eventually_pos_right : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε :=
  eventually_mem_nhdsWithin

private theorem upperCoefficient_pos : 0 < upperCoefficient := by norm_num [upperCoefficient]

/-- The conductance is asymptotic to `√ε √((1+r)c_*)` on the fixed-ratio path. -/
theorem trialConductance_scaled_limit (r : ℝ) :
    Tendsto (fun ε => trialConductance ε (r*ε)/Real.sqrt ε)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt ((1+r)*upperCoefficient))) := by
  let F (ε : ℝ) := Real.sqrt ((1+r)*(upperCoefficient+(1+r)*ε))
  have hcont : Continuous F := by dsimp only [F]; fun_prop
  have hlim : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt ((1+r)*upperCoefficient))) := by
    simpa only [F,mul_zero,add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [eventually_pos_right] with ε hε
  have hs := Real.sqrt_pos.mpr hε
  have hα : alpha ε (r*ε) = (1+r)*ε := by unfold alpha; ring
  rw [trialConductance,hα,show (1+r)*ε*(upperCoefficient+(1+r)*ε) =
    ε*((1+r)*(upperCoefficient+(1+r)*ε)) by ring,Real.sqrt_mul hε.le]
  change F ε = Real.sqrt ε*F ε/Real.sqrt ε
  field_simp [hs.ne']

/-- The loss in the trial tail tends to zero with the chosen cutoff width. -/
theorem generalTrialTail_fixedRatio_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => generalTrialTail (asymptoticTrialWidth ε) (trialResistance ε (r*ε)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let c := Real.sqrt 2/(4*upperCoefficient)
  have h := ((trialConductance_scaled_limit r).mul asymptoticTrialWidth_tendsto_zero).const_mul c
  rw [mul_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_pos_right] with ε hε
  let d := trialConductance ε (r*ε)
  let η := asymptoticTrialWidth ε
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hη : 0 < η := asymptoticTrialWidth_pos hε
  have hη2 : η^2 = Real.sqrt ε := Real.sq_sqrt hs.le
  have hα : 0 < alpha ε (r*ε) := add_pos_of_pos_of_nonneg hε (mul_nonneg hr hε.le)
  have hd : 0 < d := Real.sqrt_pos.mpr (mul_pos hα (add_pos upperCoefficient_pos hα))
  change c*(d/Real.sqrt ε*η) = generalTrialTail η d⁻¹
  unfold c generalTrialTail
  rw [← hη2]
  field_simp [upperCoefficient_pos.ne',hη.ne',hd.ne']

/-- The lower bound on the squared trial norm tends to one. -/
theorem generalTrialNorm_fixedRatio_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => generalTrialNorm (asymptoticTrialWidth ε) (trialResistance ε (r*ε)))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub (asymptoticTrialWidth_tendsto_zero.const_mul 2)
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).sub (generalTrialTail_fixedRatio_limit hr)
  simpa only [generalTrialNorm,mul_zero,sub_zero,one_pow,one_mul] using h₁.mul (h₂.pow 2)

/-- Dividing the general antiperiodic upper bound by `√ε` gives the source
constant `8 √((1+r)c_*)`. -/
theorem generalTrialUpper_fixedRatio_scaled_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => generalTrialUpper (asymptoticTrialWidth ε) (trialResistance ε (r*ε))/Real.sqrt ε)
      (𝓝[>] (0:ℝ)) (𝓝 (8*Real.sqrt ((1+r)*upperCoefficient))) := by
  have h := ((trialConductance_scaled_limit r).const_mul 8).div
    (generalTrialNorm_fixedRatio_limit hr) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  exact Eventually.of_forall fun ε => by
    let d := trialConductance ε (r*ε)
    let N := generalTrialNorm (asymptoticTrialWidth ε) (trialResistance ε (r*ε))
    change 8*(d/Real.sqrt ε)/N = (8/(d⁻¹*N))/Real.sqrt ε
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

/-- All strict positivity and size conditions in the general trial
construction hold for sufficiently small positive depth. -/
theorem generalTrial_fixedRatio_eventually_admissible {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ 0 ≤ r*ε ∧ r*ε < 1 ∧
      0 < asymptoticTrialWidth ε ∧ asymptoticTrialWidth ε < 1/2 ∧
      0 < trialResistance ε (r*ε) ∧
      generalTrialTail (asymptoticTrialWidth ε) (trialResistance ε (r*ε)) < 1 := by
  have hδ : Tendsto (fun ε : ℝ => r*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => r*ε) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hδ₁ := hδ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hW := asymptoticTrialWidth_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hTail := (generalTrialTail_fixedRatio_limit hr).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_pos_right,hδ₁,hW,hTail] with ε hε hδε hη hTailε
  have hδε₀ := mul_nonneg hr hε.le
  have hα : 0 < alpha ε (r*ε) := add_pos_of_pos_of_nonneg hε hδε₀
  have hR : 0 < trialResistance ε (r*ε) :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hα (add_pos upperCoefficient_pos hα)))
  exact ⟨hε,hδε₀,hδε,asymptoticTrialWidth_pos hε,hη,hR,hTailε⟩

end PeriodicAcoustic.Class540
