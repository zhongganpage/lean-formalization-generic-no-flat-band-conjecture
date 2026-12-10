import PeriodicAcoustic.Class49RawSignSlice
import PeriodicAcoustic.Class36SliceEnvelope

/-! The literal Class 49 slice at a quarter transverse period has a
nonreal harmonic ratio, invariant under axial translation. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class49

open Class36 Class37 Class43

/-- The marked slice where the two harmonic phases are incompatible. -/
def quarterTransversePoint : TransverseCell := ![((1/4 : ℝ) : UnitAddCircle),0]

private theorem circleFourier_quarter : fourier 1 ((1/4 : ℝ) : UnitAddCircle) = Complex.I := by
  rw [fourier_coe_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1/4 : ℝ) : ℂ) /
      ((1 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  apply Complex.ext <;>
    norm_num [Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
      Real.cos_pi_div_two,Real.sin_pi_div_two]

private theorem mFourier_g_quarter (n q r : ℤ) (t : UnitAddCircle) :
    mFourier (g n q r) (axialCirclePoint t quarterTransversePoint) =
      fourier n t*fourier q ((1/4 : ℝ) : UnitAddCircle) := by
  have h₁ (a : UnitAddCircle) (y : TransverseCell) : Fin.cases a y 1 = y 0 := rfl
  have h₂ (a : UnitAddCircle) (y : TransverseCell) : Fin.cases a y 2 = y 1 := rfl
  simp [mFourier,Fin.prod_univ_succ,g,axialCirclePoint,h₁,h₂,quarterTransversePoint,fourier_apply]

private def quarterSliceProfile : Cell → ℝ :=
  Class48.twoHarmonicProfile (fun _ => 33/20)
    (fun _ => 1/10+(3/20)*Complex.I) (fun _ => 49/100)

private theorem alpha_quarterSlice (t : UnitAddCircle) :
    alpha (axialCirclePoint t quarterTransversePoint) =
      quarterSliceProfile (axialCirclePoint t quarterTransversePoint) := by
  change alpha _ = 33/20+2*((1/10+(3/20)*Complex.I)*fourier 1 t+(49/100)*fourier 2 t).re
  simp only [alpha,cosine,sine,mFourier_g_quarter,circleFourier_quarter,fourier_zero,mul_one]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re]
  ring

/-- The actual first and second slice coefficients at the marked
quarter period have the asserted relative phase. -/
theorem axialSliceFourierCoeff_alpha_quarter :
    axialSliceFourierCoeff alpha quarterTransversePoint 1 = 1/10+(3/20)*Complex.I ∧
    axialSliceFourierCoeff alpha quarterTransversePoint 2 = 49/100 := by
  have h (j : ℤ) : axialSliceFourierCoeff alpha quarterTransversePoint j =
      axialSliceFourierCoeff quarterSliceProfile quarterTransversePoint j := by
    unfold axialSliceFourierCoeff
    congr 1
    funext t
    exact congrArg Complex.ofReal (alpha_quarterSlice t)
  rw [h,h,quarterSliceProfile,Class48.axialSliceFourierCoeff_twoHarmonicProfile,
    Class48.axialSliceFourierCoeff_twoHarmonicProfile]
  norm_num

/-- For a marked axial translation the second coefficient divided by
the square of the first is unchanged, so its imaginary part at the
quarter slice cannot vanish. -/
theorem transportedAlpha_quarter_ratio_im_ne_zero
    {ψ : Cell → ℝ} (hψ : TransverseFunction ψ) :
    ((axialSliceFourierCoeff (transportedAxialProfile alpha ψ) quarterTransversePoint 2) /
      (axialSliceFourierCoeff (transportedAxialProfile alpha ψ) quarterTransversePoint 1)^2).im ≠ 0 := by
  let z : UnitAddCircle := (ψ (axialCirclePoint 0 quarterTransversePoint) : UnitAddCircle)
  have h₂ : fourier 2 z = (fourier 1 z)^2 := by
    rw [show (2 : ℤ) = 1+1 by norm_num,fourier_add,pow_two]
  have hχ : fourier 1 z ≠ 0 := by
    have h : ‖(fourier 1 z : ℂ)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
    exact (norm_pos_iff.mp (by linarith))
  obtain ⟨h₁,h₂coeff⟩ := axialSliceFourierCoeff_alpha_quarter
  rw [transportedAxialProfile_axialSliceFourierCoeff alpha hψ,
    transportedAxialProfile_axialSliceFourierCoeff alpha hψ,h₁,h₂coeff]
  change (((fourier 2 z)*(49/100)) / ((fourier 1 z)*(1/10+(3/20)*Complex.I))^2).im ≠ 0
  rw [h₂,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ hχ)]
  norm_num [Complex.div_im,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_div]

end PeriodicAcoustic.Class49
