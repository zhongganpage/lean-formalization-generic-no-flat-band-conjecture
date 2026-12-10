import PeriodicAcoustic.Class71OpticalSeparatedDensityChart
import PeriodicAcoustic.Class71OpticalSliceSupport
import PeriodicAcoustic.Class48FrozenProfile

/-! At a zero of the transverse amplitude, the derivative of the
separated optical chart has a computable second harmonic. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class48

attribute [local instance] circleHaarMeasureSpace

private theorem opticalHarmonicPrimitive_lift (t : ℝ) :
    (fourier 2 (t : UnitAddCircle)).im = Real.sin (4*Real.pi*t) := by
  rw [fourier_coe_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (2 : ℤ) * (t : ℂ) / (1 : ℝ) =
      (((4*Real.pi*t : ℝ) : ℂ)*Complex.I) := by
    push_cast
    ring
  rw [h,Complex.exp_ofReal_mul_I_im]

theorem opticalHarmonicPrimitive_deriv (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (4*Real.pi*t)/(4*Real.pi)) (Real.cos (4*Real.pi*t)) t := by
  have h := ((hasDerivAt_id t).const_mul (4*Real.pi)).sin.div_const (4*Real.pi)
  simpa only [id_eq,mul_one,mul_div_cancel_right₀ _ (show (4:ℝ)*Real.pi ≠ 0 from (by positivity))] using h

private theorem opticalTransportedAxialCoefficient_forward_zero
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b) (j : Fin 2) (x : Cell) :
    opticalHorizontalAxialCoefficient D 0 j (displacementMap D.forward x) =
      displacementMatrix D.forward x 0 j.succ := by
  unfold opticalHorizontalAxialCoefficient
  rw [D.transportedProfile_at_forward]
  change displacementMatrix D.forward x 0 j.succ + (0:ℝ)*_ = _
  rw [zero_mul,add_zero]

theorem harmonicOptical_second_harmonic_nonzero
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (f : TransversePhase → ℝ)
    (hDensity : ∀ t y,
      opticalHarmonicTorusValue b (torusProjection (opticalLiftPoint t y)) /
        b (torusProjection (opticalLiftPoint t y)) = 1+f y*Real.cos (4*Real.pi*t))
    (y : TransversePhase) (hy : f y = 0) (j : Fin 2) (v : ℝ) (hv : v ≠ 0)
    (hF : HasDerivAt (fun s : ℝ => f (y+s • Pi.single j 1)) v 0) :
    axialSliceFourierCoeff (opticalHorizontalAxialCoefficient D 0 j)
      (fun i => (y i : UnitAddCircle)) 2 ≠ 0 := by
  let Y : TransverseCell := fun i => (y i : UnitAddCircle)
  let r := displacementLift D.forward (opticalLiftPoint 0 y) 0
  let A := displacementMatrix D.forward (torusProjection (opticalLiftPoint 0 y)) 0 j.succ
  let a := opticalHorizontalAxialCoefficient D 0 j
  let φ (t : ℝ) := Real.sin (4*Real.pi*t)/(4*Real.pi)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hLift (t : ℝ) : displacementLift D.forward (opticalLiftPoint t y) 0 = t+r := by
    rw [harmonicOptical_separated_axial_lift D f φ _ opticalHarmonicPrimitive_deriv hφ0 hDensity,hy,zero_mul,add_zero]
  have hMap (t : ℝ) : displacementMap D.forward (torusProjection (opticalLiftPoint t y)) =
      axialCirclePoint (((t+r : ℝ)) : UnitAddCircle) Y := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [← displacementLift_descends]
      change ((displacementLift D.forward (opticalLiftPoint t y) 0 : ℝ) : UnitAddCircle) = _
      rw [hLift]
      rfl
    · rw [D.hTransverse]
      rfl
  have hA (s : UnitAddCircle) :
      a (axialCirclePoint s Y) = A+(v/(4*Real.pi))*(fourier 2 (s-(r:UnitAddCircle))).im := by
    obtain ⟨t,ht⟩ := Quotient.exists_rep (s-(r:UnitAddCircle))
    change (t:UnitAddCircle) = s-(r:UnitAddCircle) at ht
    have hs : ((t+r:ℝ):UnitAddCircle) = s := by
      rw [AddCircle.coe_add,ht,sub_add_cancel]
    have h := harmonicOptical_separated_transverse_entry D f φ _ opticalHarmonicPrimitive_deriv hφ0
      hDensity t y j v hF
    rw [← hs,← hMap,opticalTransportedAxialCoefficient_forward_zero]
    rw [h,show (((t+r:ℝ):UnitAddCircle)-(r:UnitAddCircle)) = (t:UnitAddCircle) by
      rw [AddCircle.coe_add,add_sub_cancel_right]]
    rw [opticalHarmonicPrimitive_lift]
    dsimp only [φ]
    ring
  let B : ℂ := ((v/(4*Real.pi):ℝ):ℂ)*(-Complex.I/2)*fourier 2 (-(r:UnitAddCircle))
  have hf (s : UnitAddCircle) :
      twoHarmonicProfile (fun _ => A) (fun _ => 0) (fun _ => B) (axialCirclePoint s Y) =
        a (axialCirclePoint s Y) := by
    rw [hA]
    simp only [twoHarmonicProfile,zero_mul,zero_add]
    change A+2*(B*fourier 2 s).re = _
    rw [show B*fourier 2 s = ((v/(4*Real.pi):ℝ):ℂ)*(-Complex.I/2)*fourier 2 (s-(r:UnitAddCircle)) by
      have hm : fourier 2 (-(r:UnitAddCircle))*fourier 2 s = fourier 2 (s-(r:UnitAddCircle)) := by
        rw [fourier_apply,fourier_apply,fourier_apply,← Circle.coe_mul,← AddCircle.toCircle_add,
          ← zsmul_add,neg_add_eq_sub]
      dsimp only [B]
      rw [mul_assoc,hm]]
    have hscale (k : ℝ) (z : ℂ) : 2*(((k:ℂ)*(-Complex.I/2))*z).re = k*z.im := by
      simp [Complex.mul_re,Complex.mul_im]
      ring
    rw [hscale]
  have hC : axialSliceFourierCoeff a Y 2 = B := by
    have heq : axialSliceFourierCoeff a Y 2 =
        axialSliceFourierCoeff (twoHarmonicProfile (fun _ => A) (fun _ => 0) (fun _ => B)) Y 2 := by
      unfold axialSliceFourierCoeff
      exact congrArg (fun g => fourierCoeff g 2) (funext fun s => congrArg Complex.ofReal (hf s).symm)
    rw [heq,axialSliceFourierCoeff_twoHarmonicProfile]
    norm_num
  change axialSliceFourierCoeff a Y 2 ≠ 0
  rw [hC]
  unfold B
  apply mul_ne_zero
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hv (by positivity))) (by simp)
  · rw [fourier_apply]
    exact Circle.coe_ne_zero _

end PeriodicAcoustic.Class71
