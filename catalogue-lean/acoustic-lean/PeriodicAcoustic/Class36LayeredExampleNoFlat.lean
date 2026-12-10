import PeriodicAcoustic.Class36AllEnergyFirstMoment
import PeriodicAcoustic.Class36LayeredExample

/-! The literal Class 36 example is covered by the all-energy
first-moment argument at its original transverse scale. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff ComplexConjugate

namespace PeriodicAcoustic.Class36

open Class35 Class43 Class37

attribute [local instance] circleHaarMeasureSpace
local instance layerExampleNoFlatCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def exampleβ (y : TransverseCell) : ℂ := ((49/100 : ℝ) : ℂ)*fourier 1 (y 0)

private def exampleR (ε : ℝ) (x : Cell) : ℝ :=
  ε*((mFourier layerExampleLayerMode x).im*(mFourier layerExampleSecondMode x).re)

private theorem exampleFirstMode (x : Cell) :
    mFourier layerExampleFirstMode x = fourier 1 (x 0)*fourier 1 (x 1) := by
  simp [mFourier,layerExampleFirstMode,Fin.prod_univ_three]

private theorem exampleBase_eq (x : Cell) :
    firstHarmonicProfile (fun _ => 1) exampleβ x = layerExampleProfile 0 x := by
  simp only [firstHarmonicProfile,exampleβ,layerExampleProfile,zero_mul,add_zero,transversePoint,
    exampleFirstMode]
  rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
    show ((49/100 : ℝ) : ℂ)*fourier 1 (x 1)*fourier 1 (x 0) =
      ((49/100 : ℝ) : ℂ)*(fourier 1 (x 0)*fourier 1 (x 1)) by ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private theorem exampleProfile_smooth (ε : ℝ) :
    SmoothPeriodicScalar (fun x => (layerExampleProfile ε x : ℂ)) := by
  have hx₀ : ContDiff ℝ ∞ (fun x : Phase => x 0) := contDiff_apply ℝ ℝ 0
  have hx₁ : ContDiff ℝ ∞ (fun x : Phase => x 1) := contDiff_apply ℝ ℝ 1
  have hx₂ : ContDiff ℝ ∞ (fun x : Phase => x 2) := contDiff_apply ℝ ℝ 2
  have hf : ContDiff ℝ ∞ (fun x : Phase => 1+(49/50)*Real.cos (2*Real.pi*(x 0+x 1)) +
        ε*Real.sin (2*Real.pi*x 2)*Real.cos (4*Real.pi*x 0)) :=
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (hx₀.add hx₁))))).add
      ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hx₂))).mul
        (Real.contDiff_cos.comp (contDiff_const.mul hx₀)))
  change ContDiff ℝ ∞ (fun x : Phase => (layerExampleProfile ε (torusProjection x) : ℂ))
  simp_rw [layerExampleProfile_torusProjection]
  exact Complex.ofRealCLM.contDiff.comp hf

private theorem exampleR_smooth (ε : ℝ) : SmoothPeriodicScalar (fun x => (exampleR ε x : ℂ)) := by
  have he (x : Cell) : exampleR ε x = layerExampleProfile ε x-layerExampleProfile 0 x := by
    simp only [exampleR,layerExampleProfile,zero_mul,add_zero,add_sub_cancel_left]
  simp_rw [he,Complex.ofReal_sub]
  exact (exampleProfile_smooth ε).sub (exampleProfile_smooth 0)

private theorem exampleR_sliceCoeff (ε : ℝ) (y : TransverseCell) (j : ℤ) :
    axialSliceFourierCoeff (exampleR ε) y j =
      ((ε*(fourier 1 (y 1)).im/2 : ℝ) : ℂ) *
        ((Pi.single (2 : ℤ) (1 : ℂ) : ℤ → ℂ) j+(Pi.single (-2 : ℤ) (1 : ℂ) : ℤ → ℂ) j) := by
  let c : ℂ := ((ε*(fourier 1 (y 1)).im/2 : ℝ) : ℂ)
  have h₂ (t : UnitAddCircle) : mFourier layerExampleSecondMode (axialCirclePoint t y) = fourier 2 t := by
    simp [mFourier,layerExampleSecondMode,Fin.prod_univ_three,axialCirclePoint]
  have h₁ (t : UnitAddCircle) : mFourier layerExampleLayerMode (axialCirclePoint t y) = fourier 1 (y 1) := by
    have he : axialCirclePoint t y 2 = y 1 := rfl
    simp [mFourier,layerExampleLayerMode,Fin.prod_univ_three,he]
  have h (t : UnitAddCircle) :
      (exampleR ε (axialCirclePoint t y) : ℂ) =
      c*((fourier 2 : UnitAddCircle → ℂ)+(fourier (-2) : UnitAddCircle → ℂ)) t := by
    have hc : (starRingEnd ℂ) (fourier 2 t) = fourier (-2) t := by
      rw [fourier_neg]
    simp only [exampleR,h₁,h₂,Pi.add_apply,Complex.ofReal_mul,Complex.re_eq_add_conj,hc,c,
      Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  have hi (m : ℤ) : Integrable (fourier (T := (1 : ℝ)) m) AddCircle.haarAddCircle :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold axialSliceFourierCoeff
  simp_rw [h]
  rw [fourierCoeff.const_mul,fourierCoeff.add (hi 2) (hi (-2)),Pi.add_apply,
    fourierCoeff_fourier,fourierCoeff_fourier]

private def exampleBound (ε : ℝ) (j : ℤ) : ℝ :=
  if j ∈ ({2,-2} : Finset ℤ) then |ε|/2 else 0

private theorem exampleBound_nonneg (ε : ℝ) (j : ℤ) : 0 ≤ exampleBound ε j := by
  unfold exampleBound
  split_ifs <;> positivity

private theorem exampleR_sliceCoeff_le (ε : ℝ) (y : TransverseCell) (j : ℤ) :
    ‖axialSliceFourierCoeff (exampleR ε) y j‖ ≤ exampleBound ε j := by
  have hB : |(fourier 1 (y 1)).im| ≤ 1 := by
    have hN : ‖fourier 1 (y 1)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
    exact (Complex.abs_im_le_norm _).trans_eq hN
  have hc : ‖((ε*(fourier 1 (y 1)).im/2 : ℝ) : ℂ)‖ ≤ |ε|/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm : |ε| * |(fourier 1 (y 1)).im| ≤ |ε| :=
      (mul_le_mul_of_nonneg_left hB (abs_nonneg ε)).trans_eq (mul_one _)
    exact div_le_div_of_nonneg_right hm (by norm_num)
  rw [exampleR_sliceCoeff,exampleBound]
  rcases eq_or_ne j 2 with rfl | hp
  · simpa using hc
  rcases eq_or_ne j (-2) with rfl | hn
  · simpa using hc
  · simp [hp,hn,Pi.single_eq_of_ne]

/-- Every sufficiently small amplitude in the literal Class 36 example
has no flat bands at the original transverse strength. -/
theorem layerExampleField_allEnergy_noFlat_small :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ E : ℝ, ¬ Flat (layerExampleField ε) E := by
  have hβ : Continuous exampleβ := continuous_const.mul ((fourier 1).continuous.comp (continuous_apply 0))
  have hbase : SmoothPeriodicScalar (fun x => (firstHarmonicProfile (fun _ => 1) exampleβ x : ℂ)) := by
    simp_rw [exampleBase_eq]
    exact exampleProfile_smooth 0
  have hContrast (y : TransverseCell) : 2*‖exampleβ y‖ < 1 := by
    have hN : ‖fourier 1 (y 0)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
    rw [exampleβ,norm_mul,hN,mul_one,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  have ht : ContDiff ℝ ∞ (fun t : ℝ => layerExampleTransverse (t : UnitAddCircle)) := by
    simp_rw [layerExampleTransverse_coe]
    exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hPos (t : UnitAddCircle) : 0 < layerExampleTransverse t :=
    zero_lt_one.trans_le (layerExampleTransverse_floor t)
  have hPerp (t : UnitAddCircle) :
      0 < layeredPerpendicularConductivity layerExampleTransverse 0 layerExampleTransverse t := by
    simpa [layeredPerpendicularConductivity] using hPos t
  obtain ⟨δ,hδ,hst⟩ := closedSlopeFirstHarmonic_allEnergy_small_firstMoment_layered
    (fun _ => 1) continuous_const exampleβ hβ hbase hContrast
    layerExampleTransverse 0 layerExampleTransverse ht contDiff_const ht hPos hPerp
  refine ⟨δ/3,by positivity,fun ε hε E => ?_⟩
  let w := exampleBound ε
  have hSUP (j : ℤ) (hj : j ∉ ({2,-2} : Finset ℤ)) : (1+(j.natAbs : ℝ))*w j = 0 := by
    simp [w,exampleBound,hj]
  have hM : Summable (fun j : ℤ => (1+(j.natAbs : ℝ))*w j) := summable_of_ne_finset_zero hSUP
  have hδr : (∑' j : ℤ, (1+(j.natAbs : ℝ))*w j) ≤ δ := by
    rw [tsum_eq_sum hSUP,Finset.sum_pair (by decide : (2 : ℤ) ≠ -2)]
    norm_num [w,exampleBound]
    linarith only [hε]
  have hClosed := hst (exampleR ε) (exampleR_smooth ε) w (exampleBound_nonneg ε) hM
    (exampleR_sliceCoeff_le ε) hδr 0 0 (fun _ _ _ => rfl) contDiff_const E
  have hEq : closedSlopeField (fun x => firstHarmonicProfile (fun _ => 1) exampleβ x+exampleR ε x)
      (layeredTransverseMatrix layerExampleTransverse 0 layerExampleTransverse) 0 0 =
      layerExampleField ε := by
    have hProfile : (fun x => firstHarmonicProfile (fun _ => 1) exampleβ x+exampleR ε x) =
        layerExampleProfile ε := by
      funext x
      simp [exampleBase_eq,exampleR,layerExampleProfile]
    rw [hProfile]
    funext x
    simp [closedSlopeField,layerExampleField,realCoordinateDeriv]
    rfl
  rwa [← hEq]

end PeriodicAcoustic.Class36
