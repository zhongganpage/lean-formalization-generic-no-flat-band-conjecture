import PeriodicAcoustic.Class540HalfPeriodComparison

/-! Scalar restrictions forced by the general trial threshold in Class 540. -/

noncomputable section

namespace PeriodicAcoustic.Class540

/-- If a trial of mass factor at most one beats the cut threshold, the sum
of the minimum depth and its offset is already below one. -/
theorem alpha_lt_one_of_trial_window {ε δ N : ℝ} (hN : 0 < N) (hN₁ : N ≤ 1)
    (hwindow : 8/(trialResistance ε δ*N) < Real.pi^2/4) :
    alpha ε δ < 1 := by
  by_contra! hα
  have hc : 0 < upperCoefficient := by norm_num [upperCoefficient]
  have hα' : 0 ≤ alpha ε δ := zero_le_one.trans hα
  have hprod : 1 ≤ alpha ε δ*(upperCoefficient+alpha ε δ) := by
    simpa only [one_mul] using
      (mul_le_mul hα (show 1 ≤ upperCoefficient+alpha ε δ by linarith) zero_le_one hα')
  have hcond : 1 ≤ trialConductance ε δ := by
    unfold trialConductance
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hprod
  have hp : 0 < trialConductance ε δ := zero_lt_one.trans_le hcond
  have hR : trialResistance ε δ ≤ 1 := by
    change (trialConductance ε δ)⁻¹ ≤ 1
    rw [← one_div]
    exact (div_le_iff₀ hp).mpr (by simpa only [one_mul] using hcond)
  have hRN : 0 < trialResistance ε δ*N := mul_pos (inv_pos.mpr hp) hN
  have hRN₁ : trialResistance ε δ*N ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hR hN₁ hN.le (show 0 ≤ (1:ℝ) by norm_num)
  have h8 : (8:ℝ) ≤ 8/(trialResistance ε δ*N) :=
    (le_div_iff₀ hRN).mpr (by linarith only [hRN₁])
  have hπ : Real.pi^2/4 < 8 := by
    nlinarith only [Real.pi_pos,Real.pi_lt_four,
      mul_pos Real.pi_pos (sub_pos.mpr Real.pi_lt_four)]
  exact (h8.trans_lt hwindow).not_gt hπ

theorem delta_lt_one_of_trial_window {ε δ N : ℝ} (hε : 0 ≤ ε)
    (hN : 0 < N) (hN₁ : N ≤ 1) (hwindow : 8/(trialResistance ε δ*N) < Real.pi^2/4) :
    δ < 1 := by
  have h := alpha_lt_one_of_trial_window hN hN₁ hwindow
  unfold alpha at h
  linarith only [h,hε]

end PeriodicAcoustic.Class540
