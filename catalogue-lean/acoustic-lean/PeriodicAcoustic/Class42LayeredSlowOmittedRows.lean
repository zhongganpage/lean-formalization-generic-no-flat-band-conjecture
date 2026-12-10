import PeriodicAcoustic.Class44OmittedRowLevels
import PeriodicAcoustic.Class38SmoothLayerEnvelope
import PeriodicAcoustic.Class42LayeredSlowFourierSum

/-! A slow omitted row is exactly a fixed first-coordinate Fourier
envelope multiplied by the last-coordinate conductivity. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class39 Class43 Class44

attribute [local instance] circleHaarMeasureSpace

local notation "μc" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private theorem axialWeightedRow_factor_last
    (w : C(UnitAddCircle,ℂ)) (B : UnitAddCircle → ℝ) (f f₀ : C(Cell,ℂ))
    (h : ∀ x : Cell, f x = (B (x 2) : ℂ) * f₀ ![x 0,x 1,0])
    (X z : UnitAddCircle) :
    axialWeightedRow w f (X,z) = (B z : ℂ) * axialWeightedRow w f₀ (X,0) := by
  change (∫ t : UnitAddCircle, w t * f ![t,X,z] ∂μc) =
    (B z : ℂ) * ∫ t : UnitAddCircle, w t * f₀ ![t,X,0] ∂μc
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change w t * f ![t,X,z] = (B z : ℂ) * (w t * f₀ ![t,X,0])
  rw [h ![t,X,z]]
  change w t * ((B z : ℂ) * f₀ ![t,X,0]) = _
  ring

private theorem omittedPairLevel_factor_last
    (N : ℕ) (s : ℂ) (B : UnitAddCircle → ℝ)
    (f g f₀ g₀ : C(Cell,ℂ)) (r m : ℤ)
    (hf : ∀ x : Cell, f x = (B (x 2) : ℂ) * f₀ ![x 0,x 1,0])
    (hg : ∀ x : Cell, g x = (B (x 2) : ℂ) * g₀ ![x 0,x 1,0])
    (X z : UnitAddCircle) :
    omittedPairLevel N s f g r m (X,z) = (B z : ℂ) * omittedPairLevel N s f₀ g₀ r m (X,0) := by
  unfold omittedPairLevel
  split_ifs
  · simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      axialWeightedRow_factor_last _ B f f₀ hf,axialWeightedRow_factor_last _ B g g₀ hg]
    ring
  · simp

private theorem firstRowMode_add_smul (v u : C(UnitAddCircle × UnitAddCircle,ℂ)) (c : ℂ)
    (z : UnitAddCircle) (h : ℤ) :
    rowFourierCoefficient (c • v+u) h z = c*rowFourierCoefficient v h z+rowFourierCoefficient u h z := by
  let V (X : UnitAddCircle) := v (X,z)
  let U (X : UnitAddCircle) := u (X,z)
  have hv : Continuous (c • V) := (v.continuous.comp (continuous_id.prodMk continuous_const)).const_smul _
  have hu : Continuous U := u.continuous.comp (continuous_id.prodMk continuous_const)
  have hVI : Integrable (c • V) μc := hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hUI : Integrable U μc := hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [rowFourierCoefficient_apply]
  change fourierCoeff (c • V+U) h = c*fourierCoeff V h+fourierCoeff U h
  rw [fourierCoeff.add hVI hUI]
  simp only [Pi.add_apply,fourierCoeff.const_smul,smul_eq_mul]

private theorem omittedPairLevel_zero_mode (N : ℕ) (s : ℂ) (f g : C(Cell,ℂ)) (r m : ℤ)
    (hf : ∀ t, firstTransverseMode f 0 (t,0) = 0)
    (hg : ∀ t, firstTransverseMode g 0 (t,0) = 0) :
    rowFourierCoefficient (omittedPairLevel N s f g r m) 0 0 = 0 := by
  unfold omittedPairLevel
  split_ifs
  · rw [firstRowMode_add_smul,rowFourierCoefficient_axialWeightedRow,
      rowFourierCoefficient_axialWeightedRow]
    simp only [hf,hg,mul_zero,integral_zero,add_zero]
  · simp [rowFourierCoefficient_apply,fourierCoeff]

/-- The exact omitted matrix row of a slow profile with the normalized
conductivity factor has a smooth first-circle envelope. Its zero
Fourier coefficient vanishes with the two normalized slice means. -/
theorem exists_layeredSlowOmittedPairRow_factor
    (N : ℕ) (s : ℂ) (B : UnitAddCircle → ℝ)
    (d U d₀ U₀ : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U)
    (hd₀ : SmoothPeriodicScalar (fun x => (d₀ x : ℂ)))
    (hU₀ : SmoothPeriodicScalar (fun x => (U₀ x : ℂ)))
    (hdEq : ∀ x : Cell, d x = B (x 2) * d₀ ![x 0,x 1,0])
    (hUEq : ∀ x : Cell, U x = B (x 2) * U₀ ![x 0,x 1,0])
    (hdMean : ∀ t : UnitAddCircle, fourierCoeff (fun X => (d₀ ![t,X,0] : ℂ)) 0 = 0)
    (hUMean : ∀ t : UnitAddCircle, fourierCoeff (fun X => (U₀ ![t,X,0] : ℂ)) 0 = 0)
    (r m : ℤ) :
    ∃ γ : C(UnitAddCircle,ℂ), ContDiff ℝ ∞ (fun x : ℝ => γ (x : UnitAddCircle)) ∧
      fourierCoeff γ 0 = 0 ∧ ∀ X z : UnitAddCircle,
        layeredOmittedPairRow N s d U hd hU r m (X,z) = (B z : ℂ)*γ X := by
  let cd₀ : Continuous d₀ := Complex.continuous_re.comp hd₀.continuous
  let cU₀ : Continuous U₀ := Complex.continuous_re.comp hU₀.continuous
  let e₀ := layeredOmittedPairRow N s d₀ U₀ cd₀ cU₀ r m
  let γ : C(UnitAddCircle,ℂ) := ⟨fun X => e₀ (X,0),
    e₀.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨γ,?_,?_,?_⟩
  · have he₀ := layeredOmittedPairRow_smooth N s d₀ U₀ cd₀ cU₀ r m hd₀ hU₀
    have hline : ContDiff ℝ ∞ (fun t : ℝ => (![0,t,0] : Phase)) := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id
      · exact contDiff_const
    exact he₀.comp hline
  · change rowFourierCoefficient e₀ 0 0 = 0
    unfold e₀
    rw [layeredOmittedPairRow_eq_omittedPairLevel]
    exact omittedPairLevel_zero_mode N s _ _ r m hdMean hUMean
  · intro X z
    change layeredOmittedPairRow N s d U hd hU r m (X,z) =
      (B z : ℂ)*layeredOmittedPairRow N s d₀ U₀ cd₀ cU₀ r m (X,0)
    rw [layeredOmittedPairRow_eq_omittedPairLevel,layeredOmittedPairRow_eq_omittedPairLevel]
    exact omittedPairLevel_factor_last N s B _ _ _ _ r m
      (fun x => by simp only [ContinuousMap.coe_mk,hdEq,Complex.ofReal_mul])
      (fun x => by simp only [ContinuousMap.coe_mk,hUEq,Complex.ofReal_mul]) X z

end PeriodicAcoustic.Class42
