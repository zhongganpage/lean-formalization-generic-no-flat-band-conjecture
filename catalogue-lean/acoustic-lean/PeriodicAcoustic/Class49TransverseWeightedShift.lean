import PeriodicAcoustic.Class35TransverseFibre
import Mathlib.Tactic

/-! A bounded weighted vertical shift in the physical transverse mass space. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class49

open Class35

attribute [local instance] circleHaarMeasureSpace

/-- One second-transverse Fourier step. -/
def verticalFrequency : TransverseFrequency := ![0,1]

private abbrev TransverseCoefficients := lp (fun _ : TransverseFrequency => ℂ) 2

private theorem coefficients_summable (f : TransverseCoefficients) :
    Summable (fun m => ‖f m‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp f.property

private theorem coefficients_norm_sq (f : TransverseCoefficients) :
    ‖f‖^2 = ∑' m, ‖f m‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) f

private def weightedShiftValue (w : TransverseFrequency → ℂ) (C : ℝ)
    (hw : ∀ m, ‖w m‖ ≤ C) (f : TransverseCoefficients) : TransverseCoefficients := by
  let c (m : TransverseFrequency) := w (m-verticalFrequency)*f (m-verticalFrequency)
  have hInjective : Function.Injective (fun m : TransverseFrequency => m-verticalFrequency) :=
    fun _ _ h => add_right_cancel (by simpa only [sub_eq_add_neg] using h)
  have hSum := (coefficients_summable f).comp_injective hInjective
  refine ⟨c,memℓp_gen ?_⟩
  have h : Summable (fun m => ‖c m‖^2) := (hSum.mul_left (C^2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun m => by
      dsimp only [c,Function.comp_def]
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw _) 2) (sq_nonneg _)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

private theorem weightedShiftValue_apply (w : TransverseFrequency → ℂ) (C : ℝ)
    (hw : ∀ m, ‖w m‖ ≤ C) (f : TransverseCoefficients) (m : TransverseFrequency) :
    weightedShiftValue w C hw f m = w (m-verticalFrequency)*f (m-verticalFrequency) := rfl

private def weightedShiftLinear (w : TransverseFrequency → ℂ) (C : ℝ)
    (hw : ∀ m, ‖w m‖ ≤ C) : TransverseCoefficients →ₗ[ℂ] TransverseCoefficients where
  toFun := weightedShiftValue w C hw
  map_add' f g := by
    apply lp.ext
    funext m
    simp only [weightedShiftValue_apply,lp.coeFn_add,Pi.add_apply,mul_add]
  map_smul' a f := by
    apply lp.ext
    funext m
    simp only [weightedShiftValue_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

private theorem weightedShiftValue_norm_le (w : TransverseFrequency → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ m, ‖w m‖ ≤ C) (f : TransverseCoefficients) :
    ‖weightedShiftValue w C hw f‖ ≤ C*‖f‖ := by
  let v := weightedShiftValue w C hw f
  have hInjective : Function.Injective (fun m : TransverseFrequency => m-verticalFrequency) :=
    fun _ _ h => add_right_cancel (by simpa only [sub_eq_add_neg] using h)
  have hSum := (coefficients_summable f).comp_injective hInjective
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  change ‖v‖^2 ≤ (C*‖f‖)^2
  calc
    _ = ∑' m, ‖v m‖^2 := coefficients_norm_sq v
    _ ≤ ∑' m, C^2*‖f (m-verticalFrequency)‖^2 := by
      apply (coefficients_summable v).tsum_le_tsum _ (hSum.mul_left _)
      intro m
      rw [show v m = _ from weightedShiftValue_apply w C hw f m,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw _) 2) (sq_nonneg _)
    _ = (C*‖f‖)^2 := by
      rw [tsum_mul_left,mul_pow,coefficients_norm_sq f]
      congr 1
      have he := (Equiv.addRight (-verticalFrequency)).tsum_eq (fun m : TransverseFrequency => ‖f m‖^2)
      change (∑' m : TransverseFrequency, ‖f (m + -verticalFrequency)‖^2) = _ at he
      simpa only [sub_eq_add_neg] using he

private def weightedShiftCLM (w : TransverseFrequency → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ m, ‖w m‖ ≤ C) : TransverseCoefficients →L[ℂ] TransverseCoefficients :=
  (weightedShiftLinear w C hw).mkContinuous C (weightedShiftValue_norm_le w C hC hw)

/-- Push a coefficient at m to m+(0,1) and multiply it by w(m).
The continuous linear map acts on the actual transverse L² space. -/
def transverseWeightedVerticalShift (w : TransverseFrequency → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ m, ‖w m‖ ≤ C) : TransverseL2 →L[ℂ] TransverseL2 :=
  ((mFourierBasis (d := Fin 2)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((weightedShiftCLM w C hC hw).comp
      ((mFourierBasis (d := Fin 2)).repr.toContinuousLinearEquiv.toContinuousLinearMap))

theorem transverseWeightedVerticalShift_coeff (w : TransverseFrequency → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ m, ‖w m‖ ≤ C) (f : TransverseL2) (m : TransverseFrequency) :
    mFourierCoeff (transverseWeightedVerticalShift w C hC hw f) m =
      w (m-verticalFrequency)*mFourierCoeff f (m-verticalFrequency) := by
  rw [← mFourierBasis_repr]
  change (mFourierBasis (d := Fin 2)).repr
    ((mFourierBasis (d := Fin 2)).repr.symm (weightedShiftValue w C hw ((mFourierBasis (d := Fin 2)).repr f))) m = _
  rw [LinearIsometryEquiv.apply_symm_apply,weightedShiftValue_apply,mFourierBasis_repr]

theorem transverseWeightedVerticalShift_opNorm_le (w : TransverseFrequency → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ m, ‖w m‖ ≤ C) : ‖transverseWeightedVerticalShift w C hC hw‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  change ‖(mFourierBasis (d := Fin 2)).repr.symm
    (weightedShiftValue w C hw ((mFourierBasis (d := Fin 2)).repr f))‖ ≤ C*‖f‖
  rw [LinearIsometryEquiv.norm_map,← (mFourierBasis (d := Fin 2)).repr.norm_map f]
  exact weightedShiftValue_norm_le w C hC hw _

end PeriodicAcoustic.Class49
