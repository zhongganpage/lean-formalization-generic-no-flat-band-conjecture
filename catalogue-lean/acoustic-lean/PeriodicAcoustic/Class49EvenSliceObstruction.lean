import PeriodicAcoustic.Class49QuarterSlice
import PeriodicAcoustic.Class38BridgeSliceEntries

/-! A real even slice has real Fourier coefficients, whereas the marked
quarter slice of the Class 49 tensor has a translation-invariant nonreal
ratio. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class49

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace
local instance quarterEvenCircleHaar : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

private theorem fourier_inversion (j : ℤ) (t : UnitAddCircle) :
    fourier j (-t) = fourier (-j) t := by
  have hz (z : ℂ) (h : ‖z‖ = 1) : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnon := hz (fourier j t) (by rw [fourier_apply,Circle.norm_coe])
  apply mul_right_cancel₀ hnon
  have hadd : fourier j ((-t)+t) = fourier j (-t)*fourier j t := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rw [← hadd,neg_add_cancel,fourier_eval_zero,← fourier_add,neg_add_cancel,fourier_zero]

private theorem axialSliceFourierCoeff_im_eq_zero_of_even (α : Cell → ℝ) (y : TransverseCell)
    (h : ∀ t : UnitAddCircle, α (axialCirclePoint (-t) y) = α (axialCirclePoint t y))
    (j : ℤ) : (axialSliceFourierCoeff α y j).im = 0 := by
  have heq : axialSliceFourierCoeff α y (-j) = axialSliceFourierCoeff α y j := by
    unfold axialSliceFourierCoeff fourierCoeff
    simp only [smul_eq_mul,neg_neg]
    let f (t : UnitAddCircle) := fourier j t * (α (axialCirclePoint t y) : ℂ)
    calc
      (∫ t, f t) = ∫ t, f (-t) := (integral_neg_eq_self f (volume : Measure UnitAddCircle)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun t => by
        simp only [f,fourier_inversion,h])
  rw [axialSliceFourierCoeff_neg] at heq
  have him := congrArg Complex.im heq
  rw [Complex.conj_im] at him
  linarith only [him]

/-- At the marked quarter point, no axial translation can make the
literal Class 49 slice even. -/
theorem transportedAlpha_quarter_not_even
    {ψ : Cell → ℝ} (hψ : TransverseFunction ψ) :
    ¬ ∀ t : UnitAddCircle,
      transportedAxialProfile alpha ψ (axialCirclePoint (-t) quarterTransversePoint) =
        transportedAxialProfile alpha ψ (axialCirclePoint t quarterTransversePoint) := by
  intro h
  have h1 := axialSliceFourierCoeff_im_eq_zero_of_even (transportedAxialProfile alpha ψ)
    quarterTransversePoint h 1
  have h2 := axialSliceFourierCoeff_im_eq_zero_of_even (transportedAxialProfile alpha ψ)
    quarterTransversePoint h 2
  apply transportedAlpha_quarter_ratio_im_ne_zero hψ
  simp only [Complex.div_im,pow_two,Complex.mul_im,h1,h2,mul_zero,zero_mul,add_zero,sub_zero,zero_div]

end PeriodicAcoustic.Class49
