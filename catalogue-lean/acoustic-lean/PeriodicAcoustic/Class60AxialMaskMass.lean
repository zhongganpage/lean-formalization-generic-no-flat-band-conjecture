import PeriodicAcoustic.Class60FullAxialLocalization
import PeriodicAcoustic.Class60FourierMassBound

/-! The axial masks on the physical Fourier sequence partition its mass. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class60

theorem axialFourierMask_norm_sq (ψ : ℝ → ℝ) (f : Index → ℂ) (n : Index) :
    ‖axialFourierMask ψ f n‖ ^ 2 = ψ (n 0 : ℝ) ^ 2 * ‖f n‖ ^ 2 := by
  simp only [axialFourierMask, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem axialFourierMask_norm_le (ψ : ℝ → ℝ) (hψ : ∀ x, |ψ x| ≤ 1) (f : Index → ℂ)
    (n : Index) : ‖axialFourierMask ψ f n‖ ≤ ‖f n‖ := by
  rw [axialFourierMask, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hψ _)

theorem axialFourierMask_summable_sq (ψ : ℝ → ℝ) (hψ : ∀ x, |ψ x| ≤ 1) {f : Index → ℂ}
    (hf : Summable fun n : Index => ‖f n‖ ^ 2) :
    Summable fun n : Index => ‖axialFourierMask ψ f n‖ ^ 2 :=
  hf.of_nonneg_of_le (fun _ => sq_nonneg _) fun n =>
    pow_le_pow_left₀ (norm_nonneg _) (axialFourierMask_norm_le ψ hψ f n) 2

theorem axialFourierMask_mass_le (ψ : ℝ → ℝ) (hψ : ∀ x, |ψ x| ≤ 1) {f : Index → ℂ}
    (hf : Summable fun n : Index => ‖f n‖ ^ 2) :
    fourierSquareMass (axialFourierMask ψ f) ≤ fourierSquareMass f :=
  (axialFourierMask_summable_sq ψ hψ hf).tsum_le_tsum (fun n =>
    pow_le_pow_left₀ (norm_nonneg _) (axialFourierMask_norm_le ψ hψ f n) 2) hf

theorem axialFourierMask_cutoff_mass_partition (N : ℝ) (f : Index → ℂ)
    (hf : Summable fun n : Index => ‖f n‖ ^ 2) :
    fourierSquareMass (axialFourierMask (axialCutoffLow N) f) +
      fourierSquareMass (axialFourierMask (axialCutoffHigh N) f) = fourierSquareMass f := by
  have hL := axialFourierMask_summable_sq (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _) hf
  have hH := axialFourierMask_summable_sq (axialCutoffHigh N) (fun _ => Real.abs_sin_le_one _) hf
  unfold fourierSquareMass
  rw [← hL.tsum_add hH]
  apply tsum_congr
  intro n
  rw [axialFourierMask_norm_sq, axialFourierMask_norm_sq, ← add_mul, axialCutoff_partition, one_mul]

theorem axialFourierMask_high_eq_zero_of_inner {N : ℝ} (hN : 0 < N) (f : Index → ℂ)
    (n : Index) (hn : |(n 0 : ℝ)| ≤ N) : axialFourierMask (axialCutoffHigh N) f n = 0 := by
  simp only [axialFourierMask, axialCutoffHigh, axialCutoffAngle_eq_zero hN hn, Real.sin_zero,
    Complex.ofReal_zero, zero_mul]

theorem axialFourierMask_low_eq_zero_of_outer {N : ℝ} (hN : 0 < N) (f : Index → ℂ)
    (n : Index) (hn : 2 * N ≤ |(n 0 : ℝ)|) : axialFourierMask (axialCutoffLow N) f n = 0 := by
  simp only [axialFourierMask, axialCutoffLow, axialCutoffAngle_eq_pi_div_two hN hn,
    Real.cos_pi_div_two, Complex.ofReal_zero, zero_mul]

end PeriodicAcoustic.Class60
