import PeriodicAcoustic.Class71OpticalSeparatedDensityChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A positive reciprocal axial profile has a transverse bump with a
nonzero derivative at its interior zero and a disjoint density bump. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem opticalFourier_lift (n : ℤ) (t : ℝ) :
    fourier (T := 1) n (t : UnitAddCircle) =
      Complex.exp (((2*Real.pi*(n:ℝ)*t:ℝ):ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  simp
  ring

theorem localizedOptical_fourier_re_lift (n : ℤ) (t : ℝ) :
    (fourier n (t:UnitAddCircle)).re = Real.cos (2*Real.pi*(n:ℝ)*t) := by
  rw [opticalFourier_lift,Complex.exp_ofReal_mul_I_re]

private theorem opticalFourier_im_lift (n : ℤ) (t : ℝ) :
    (fourier n (t:UnitAddCircle)).im = Real.sin (2*Real.pi*(n:ℝ)*t) := by
  rw [opticalFourier_lift,Complex.exp_ofReal_mul_I_im]

def localizedOpticalAmplitude (t : UnitAddCircle) : ℝ :=
  (1/4)*Real.smoothTransition ((fourier 1 t).re)*(fourier 1 t).im

def localizedOpticalAmplitudeLift (y : TransversePhase) : ℝ :=
  (1/4)*Real.smoothTransition (Real.cos (2*Real.pi*y 0))*Real.sin (2*Real.pi*y 0)

theorem localizedOpticalAmplitude_eval_lift (y : TransversePhase) :
    localizedOpticalAmplitude (y 0 : UnitAddCircle) = localizedOpticalAmplitudeLift y := by
  simp only [localizedOpticalAmplitude,localizedOpticalAmplitudeLift,localizedOptical_fourier_re_lift,opticalFourier_im_lift,
    Int.cast_one,mul_one]

theorem localizedOpticalAmplitudeLift_zero : localizedOpticalAmplitudeLift 0 = 0 := by
  simp [localizedOpticalAmplitudeLift]

theorem localizedOpticalAmplitudeLift_deriv :
    HasDerivAt (fun s : ℝ => localizedOpticalAmplitudeLift ((0 : TransversePhase)+s • Pi.single 0 1))
      (Real.pi/2) 0 := by
  have hx : HasDerivAt (fun s : ℝ => 2*Real.pi*s) (2*Real.pi) 0 := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi)
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hy := (hs.differentiable (by simp) (Real.cos (2*Real.pi*(0:ℝ)))).hasDerivAt.comp 0 hx.cos
  have h := (hy.mul hx.sin).const_mul (1/4:ℝ)
  have he : (fun s : ℝ => localizedOpticalAmplitudeLift ((0 : TransversePhase)+s • Pi.single 0 1)) =
      (fun s : ℝ => (1/4)*Real.smoothTransition (Real.cos (2*Real.pi*s))*Real.sin (2*Real.pi*s)) := by
    funext s
    simp [localizedOpticalAmplitudeLift]
  rw [he]
  simpa only [Function.comp_def,Pi.mul_apply,mul_zero,Real.cos_zero,Real.sin_zero,Real.smoothTransition.one,
    neg_zero,zero_mul,mul_zero,one_mul,add_zero,zero_add,← mul_assoc,show (1/4:ℝ)*(2*Real.pi) = Real.pi/2 by ring] using h

private def localizedOpticalReciprocal (x : Cell) : ℝ :=
  1+localizedOpticalAmplitude (x 1)*(fourier 2 (x 0)).re

private theorem localizedOpticalReciprocal_continuous : Continuous localizedOpticalReciprocal := by
  unfold localizedOpticalReciprocal localizedOpticalAmplitude
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (continuous_const : Continuous (fun _ : Cell => (1:ℝ))).add
    ((( (continuous_const : Continuous (fun _ : Cell => (1/4:ℝ))).mul
    (hs.continuous.comp
      (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply 1))))).mul
    (Complex.continuous_im.comp ((fourier 1).continuous.comp (continuous_apply 1)))).mul
      (Complex.continuous_re.comp ((fourier 2).continuous.comp (continuous_apply 0))))

private theorem localizedOpticalReciprocal_lb (x : Cell) : (3/4:ℝ) ≤ localizedOpticalReciprocal x := by
  have h1 : ‖fourier 1 (x 1)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have h2 : ‖fourier 2 (x 0)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have hi := Complex.abs_im_le_norm (fourier 1 (x 1))
  have hr := Complex.abs_re_le_norm (fourier 2 (x 0))
  rw [h1] at hi
  rw [h2] at hr
  have hs := Real.smoothTransition.le_one (fourier 1 (x 1)).re
  have hs0 := Real.smoothTransition.nonneg (fourier 1 (x 1)).re
  have habs : |localizedOpticalAmplitude (x 1)*(fourier 2 (x 0)).re| ≤ 1/4 := by
    unfold localizedOpticalAmplitude
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ)),abs_of_nonneg hs0]
    have ha := mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (1/4:ℝ))
    have hab := mul_le_mul ha hi (abs_nonneg _) (by norm_num)
    have hc := mul_le_mul hab hr (abs_nonneg _) (by norm_num)
    simpa using hc
  unfold localizedOpticalReciprocal
  linarith only [(abs_le.mp habs).1]

private theorem localizedOpticalReciprocal_pos (x : Cell) : 0 < localizedOpticalReciprocal x :=
  (by norm_num : 0 < (3/4:ℝ)).trans_le (localizedOpticalReciprocal_lb x)

def localizedOpticalAxialProfile : C(Cell,ℝ) :=
  ⟨fun x => (localizedOpticalReciprocal x)⁻¹,
    localizedOpticalReciprocal_continuous.inv₀ (fun x => (localizedOpticalReciprocal_pos x).ne')⟩

theorem localizedOpticalAxialProfile_pos (x : Cell) : 0 < localizedOpticalAxialProfile x :=
  inv_pos.mpr (localizedOpticalReciprocal_pos x)

theorem localizedOpticalAxialProfile_lt_two (x : Cell) : localizedOpticalAxialProfile x < 2 := by
  change (localizedOpticalReciprocal x)⁻¹ < 2
  rw [inv_eq_one_div,div_lt_iff₀ (localizedOpticalReciprocal_pos x)]
  linarith only [localizedOpticalReciprocal_lb x]

theorem localizedOpticalAxialProfile_smooth :
    ContDiff ℝ ∞ (localizedOpticalAxialProfile ∘ torusProjection) := by
  have hd : ContDiff ℝ ∞ (localizedOpticalReciprocal ∘ torusProjection) := by
    have hCoord (i : Fin 3) : ContDiff ℝ ∞ (fun p : Phase => p i) := contDiff_apply ℝ ℝ i
    have hSin : ContDiff ℝ ∞ (fun p : Phase => Real.sin (2*Real.pi*p 1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul (hCoord 1))
    have hCos : ContDiff ℝ ∞ (fun p : Phase => Real.cos (2*Real.pi*p 1)) :=
      Real.contDiff_cos.comp (contDiff_const.mul (hCoord 1))
    have ht : ContDiff ℝ ∞ (fun p : Phase => Real.cos (4*Real.pi*p 0)) :=
      Real.contDiff_cos.comp (contDiff_const.mul (hCoord 0))
    have hfour : 2*Real.pi*(2:ℝ) = 4*Real.pi := by ring
    simp only [Function.comp_def,localizedOpticalReciprocal,localizedOpticalAmplitude,torusProjection,
      localizedOptical_fourier_re_lift,opticalFourier_im_lift,Int.cast_one,Int.cast_ofNat,mul_one,hfour]
    exact contDiff_const.add (((contDiff_const.mul (Real.smoothTransition.contDiff.comp hCos)).mul hSin).mul ht)
  exact hd.inv (fun p => (localizedOpticalReciprocal_pos (torusProjection p)).ne')

theorem localizedOpticalHarmonicMean_eq_one (x : Cell) :
    opticalHarmonicTorusValue localizedOpticalAxialProfile x = 1 := by
  have hInt : (∫ t : UnitAddCircle, fourier (T := 1) 2 t) = 0 := by
    change (∫ t : UnitAddCircle, fourier 2 t ∂AddCircle.haarAddCircle) = 0
    have h := congrFun (fourierCoeff_fourier (T := 1) 2) 0
    simpa only [fourierCoeff,neg_zero,fourier_zero,ContinuousMap.one_apply,one_smul,
      Pi.single_eq_of_ne (by decide : (0 : ℤ) ≠ 2)] using h
  have hf : Integrable (fun t : UnitAddCircle => fourier (T := 1) 2 t) :=
    (fourier 2).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRe : (∫ t : UnitAddCircle, (fourier 2 t).re) = 0 := by
    rw [show (∫ t : UnitAddCircle, (fourier 2 t).re) =
        (∫ t : UnitAddCircle, fourier (T := 1) 2 t).re from integral_re hf,hInt,Complex.zero_re]
  let a := localizedOpticalAmplitude (x 1)
  have hEq (t : UnitAddCircle) :
      (localizedOpticalAxialProfile (axialCirclePoint t (transversePoint x)))⁻¹ =
        1+a*(fourier 2 t).re := by
    change (localizedOpticalReciprocal (axialCirclePoint t (transversePoint x)))⁻¹⁻¹ = _
    rw [inv_inv]
    rfl
  unfold opticalHarmonicTorusValue
  simp_rw [hEq]
  have hfRe : Integrable (fun t : UnitAddCircle => (fourier 2 t).re) := hf.re
  rw [integral_add (integrable_const (1:ℝ)) (hfRe.const_mul a),integral_const_mul,hRe,mul_zero,add_zero]
  simp

theorem localizedOpticalDensity_formula (t : ℝ) (y : TransversePhase) :
    opticalHarmonicTorusValue localizedOpticalAxialProfile (torusProjection (opticalLiftPoint t y)) /
      localizedOpticalAxialProfile (torusProjection (opticalLiftPoint t y)) =
      1+localizedOpticalAmplitudeLift y*Real.cos (4*Real.pi*t) := by
  rw [localizedOpticalHarmonicMean_eq_one]
  change (1:ℝ)/(localizedOpticalReciprocal (torusProjection (opticalLiftPoint t y)))⁻¹ = _
  rw [one_div,inv_inv]
  change 1+localizedOpticalAmplitude (y 0:UnitAddCircle)*(fourier 2 (t:UnitAddCircle)).re = _
  rw [localizedOpticalAmplitude_eval_lift,localizedOptical_fourier_re_lift]
  push_cast
  congr 2
  ring

def localizedOpticalOffSupport (y : TransverseCell) : ℝ :=
  Real.smoothTransition (-(fourier 1 (y 0)).re)

theorem localizedOpticalOffSupport_nonneg (y : TransverseCell) : 0 ≤ localizedOpticalOffSupport y :=
  Real.smoothTransition.nonneg _

theorem localizedOpticalOffSupport_positive_at_half :
    0 < localizedOpticalOffSupport (fun _ => ((1/2:ℝ):UnitAddCircle)) := by
  unfold localizedOpticalOffSupport
  rw [localizedOptical_fourier_re_lift,show 2*Real.pi*((1:ℤ):ℝ)*(1/2) = Real.pi by push_cast; ring,
    Real.cos_pi,neg_neg,Real.smoothTransition.one]
  norm_num

theorem localizedOpticalAmplitudeLift_eventually_zero
    (y : TransversePhase)
    (hy : 0 < localizedOpticalOffSupport (fun j => (y j:UnitAddCircle))) (j : Fin 2) :
    ∀ᶠ s in 𝓝 (0:ℝ), localizedOpticalAmplitudeLift (y+s • Pi.single j 1) = 0 := by
  have hc : Real.cos (2*Real.pi*y 0) < 0 := by
    simp only [localizedOpticalOffSupport,localizedOptical_fourier_re_lift,Int.cast_one,mul_one] at hy
    by_contra! h
    rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr h)] at hy
    exact (lt_irrefl 0) hy
  have hcont : Continuous (fun s : ℝ => Real.cos (2*Real.pi*(y+s • (Pi.single j (1:ℝ) : TransversePhase)) 0)) :=
    Real.continuous_cos.comp (continuous_const.mul ((continuous_apply 0).comp
      (continuous_const.add (continuous_id.smul continuous_const))))
  have hneg : ∀ᶠ s in 𝓝 (0:ℝ), Real.cos (2*Real.pi*(y+s • (Pi.single j (1:ℝ) : TransversePhase)) 0) < 0 :=
    (hcont.continuousAt.eventually_lt continuousAt_const) (by simpa using hc)
  filter_upwards [hneg] with s hs
  unfold localizedOpticalAmplitudeLift
  rw [Real.smoothTransition.zero_of_nonpos hs.le,mul_zero,zero_mul]

end PeriodicAcoustic.Class71
