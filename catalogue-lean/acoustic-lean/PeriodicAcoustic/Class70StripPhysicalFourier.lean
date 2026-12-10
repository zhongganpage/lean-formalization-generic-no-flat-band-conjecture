import PeriodicAcoustic.Class70StripFourierDecay
import PeriodicAcoustic.DisplacementCharacters
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The complex contour estimate for the actual normalized torus
Fourier coefficients of an analytic physical coefficient. -/

noncomputable section

open UnitAddTorus Set MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic.Class70

attribute [local instance] circleHaarMeasureSpace

private theorem stripCellProjection_preserving :
    MeasurePreserving torusProjection (Measure.pi (fun _ : Fin 3 => stripUnitIntervalMeasure))
      (volume : Measure Cell) := by
  have h : MeasurePreserving (fun t : ℝ => (t : UnitAddCircle))
      stripUnitIntervalMeasure AddCircle.haarAddCircle := by
    simpa only [stripUnitIntervalMeasure,zero_add,AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one,one_smul] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  exact measurePreserving_pi (fun _ : Fin 3 => stripUnitIntervalMeasure)
    (fun _ : Fin 3 => AddCircle.haarAddCircle) (fun _ => h)

private theorem character_eq_stripFourierExponent (n : Index) (t : Phase) :
    mFourier (-n) (torusProjection t) = Complex.exp (stripFourierExponent n (stripHeightLift 0 t)) := by
  simp only [mFourier,ContinuousMap.coe_mk,torusProjection,fourier_coe_apply,Complex.exp_sum,
    stripFourierExponent,stripHeightLift,Pi.zero_apply,Complex.ofReal_zero,zero_mul,add_zero]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem mFourierCoeff_eq_stripBoxFourierIntegral
    (g : Cell → ℂ) (hg : Continuous g) (f : (Fin 3 → ℂ) → ℂ)
    (hReal : ∀ t : Phase, f (stripHeightLift 0 t) = g (torusProjection t)) (n : Index) :
    mFourierCoeff g n = stripBoxFourierIntegral f n := by
  let F (x : Cell) : ℂ := mFourier (-n) x*g x
  have hF : Continuous F := (mFourier (-n)).continuous.mul hg
  have hMap : AEStronglyMeasurable F
      (Measure.map torusProjection (Measure.pi (fun _ : Fin 3 => stripUnitIntervalMeasure))) := by
    rw [stripCellProjection_preserving.map_eq]
    exact hF.aestronglyMeasurable
  change (∫ x, F x) = _
  rw [← stripCellProjection_preserving.map_eq, integral_map stripCellProjection_preserving.aemeasurable hMap]
  unfold stripBoxFourierIntegral stripBoxIntegral
  congr 1
  funext t
  simp only [F,hReal,character_eq_stripFourierExponent,mul_comm]

/-- The weighted Fourier norm of the actual torus coefficient can use
any coordinate widths strictly below those of its analytic extension. -/
theorem norm_mFourierCoeff_le_of_coordinateStrip
    (g : Cell → ℂ) (hg : Continuous g) (f : (Fin 3 → ℂ) → ℂ)
    (hReal : ∀ t : Phase, f (stripHeightLift 0 t) = g (torusProjection t))
    (w ρ : Fin 3 → ℝ) (M : ℝ) (hρ : ∀ j, 0 ≤ ρ j) (hWidth : ∀ j, ρ j < w j)
    (hf : AnalyticOnNhd ℂ f (coordinateStrip w))
    (hPer : ∀ i z, z ∈ coordinateStrip w → f (z+Pi.single i 1) = f z)
    (hM : ∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) → ‖f z‖ ≤ M) (n : Index) :
    ‖mFourierCoeff g n‖ ≤ M*Real.exp (-(∑ j, (2*Real.pi)*ρ j*|(n j : ℝ)|)) := by
  rw [mFourierCoeff_eq_stripBoxFourierIntegral g hg f hReal n]
  exact norm_stripBoxFourierIntegral_le f w ρ M hρ hWidth hf hPer hM n

end PeriodicAcoustic.Class70
