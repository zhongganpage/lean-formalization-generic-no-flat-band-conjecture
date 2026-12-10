import PeriodicAcoustic.Class20RiccatiLeftInverseSymbol
import PeriodicAcoustic.Class70StripFourierContour

/-! Apply the proven contour estimate to the actual holomorphic
left inverse and obtain a summable exponential shift envelope. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class20

/-- The left inverse in the Riccati channel has an order-minus-one
exponentially decaying axial Fourier array on every smaller strip. -/
theorem exists_riccatiLeftInverse_stripFourierEnvelope
    {r v : ℂ → ℂ} {σ ρ h c M e τ B : ℝ} {η : ℂ}
    (hρ : 0 ≤ ρ) (hWidth : ρ < σ) (hh : 0 < h) (hB : 0 ≤ B)
    (hr : DifferentiableOn ℂ r {z : ℂ | |z.im| < σ})
    (hv : ContinuousOn v {z : ℂ | |z.im| < σ})
    (hrP : ∀ z : ℂ, |z.im| < σ → r (z+1) = r z)
    (hBound : ∀ z : ℂ, |z.im| < σ → ‖r z‖ ≤ B)
    (hvRe : ∀ z : ℂ, |z.im| < σ → c ≤ (v z).re)
    (hvMean : ∀ z : ℂ, |z.im| < σ → (jointAxialMean (1 : ℂ) v z).re ≤ M)
    (hCorrection : ∀ z : ℂ, |z.im| < σ → ‖r z-v z‖ ≤ e)
    (hηIm : -τ ≤ η.im) (hMargin : 0 < 1+2*c-M-3*e-τ) :
    ∃ C > (0 : ℝ), ∃ w : ℂ → ℂ, AnalyticOnNhd ℂ w {z : ℂ | |z.im| < σ} ∧
      (∀ z : ℂ, |z.im| < σ → w (z+1) = w z) ∧
      (∀ n : ℤ,
        ‖Class70.stripFourierIntegral w n‖ ≤
          (C/(1+|η.re|))*Real.exp (-(2*Real.pi*|(n : ℝ)| * ρ))) ∧
      ∀ z : ℂ, |z.im| < σ → ∀ t : ℝ,
        axialFirstOrder h (fun s : ℝ => η+Complex.I*jointRiccatiLeftCoefficient
          (1 : ℂ) r (z+(s : ℂ))) (fun s : ℝ => w (z+(s : ℂ))) t = 1 := by
  let U : Set ℂ := {z | |z.im| < σ}
  have hU : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  have hShift (z : ℂ) (hz : z ∈ U) (s : ℝ) : z+(s : ℂ) • (1 : ℂ) ∈ U := by
    change |(z+(s : ℂ)*1).im| < σ
    change |z.im| < σ at hz
    simpa only [mul_one,Complex.add_im,Complex.ofReal_im,add_zero] using hz
  obtain ⟨C,hC,w,hW,hWP,hNW,hEq⟩ := exists_jointRiccatiLeftInverseSymbol
    (U := U) hU hShift (d := (1 : ℂ)) (η := fun _ => η)
    hr hv (differentiableOn_const _) hrP (fun _ _ _ => rfl) hh hB hBound
    hvRe hvMean hCorrection (fun _ _ => hηIm) hMargin
  have hWA := hW.analyticOnNhd hU
  refine ⟨C,hC,w,hWA,hWP,fun n => ?_,fun z hz t => ?_⟩
  · exact Class70.norm_stripFourierIntegral_le w σ ρ (C/(1+|η.re|)) hρ hWidth hWA hWP
      (fun z hz => hNW z (hz.trans_lt hWidth)) n
  · simpa only [smul_eq_mul,mul_one] using hEq z hz t

/-- Axial and transverse scaling in the Class 20 normalization
preserves the exponential coefficient envelope on a bounded annulus. -/
theorem norm_scaled_stripFourierIntegral_le {f : ℂ → ℂ} {n : ℤ} {C ρ η ν R : ℝ}
    (hν : 0 ≤ ν) (hR : ν ≤ R)
    (hF : ‖Class70.stripFourierIntegral f n‖ ≤
       (C/(1+|η|))*Real.exp (-(2*Real.pi*|(n : ℝ)| * ρ))) :
    Real.sqrt (1+η^2+ν^2)*‖Class70.stripFourierIntegral f n‖ ≤
      (C*(1+R))*Real.exp (-(2*Real.pi*|(n : ℝ)| * ρ)) := by
  let W := Real.exp (-(2*Real.pi*|(n : ℝ)| * ρ))
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hR₀ : 0 ≤ R := hν.trans hR
  have hScale : Real.sqrt (1+η^2+ν^2) ≤ (1+|η|)*(1+R) := by
    have hM : 0 ≤ 1+|η|+ν := by positivity
    calc
      _ ≤ Real.sqrt ((1+|η|+ν)^2) := Real.sqrt_le_sqrt (by
        rw [← sq_abs η]
        nlinarith only [hν,abs_nonneg η,mul_nonneg (abs_nonneg η) hν])
      _ = 1+|η|+ν := Real.sqrt_sq hM
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg η) hR₀]
  calc
    _ ≤ ((1+|η|)*(1+R))*((C/(1+|η|))*W) :=
      mul_le_mul hScale hF (norm_nonneg _) (by positivity)
    _ = _ := by
      change (1+|η|)*(1+R)*(C/(1+|η|)*W) = C*(1+R)*W
      have hη : 1+|η| ≠ 0 := by positivity
      field_simp [hη]

end PeriodicAcoustic.Class20
