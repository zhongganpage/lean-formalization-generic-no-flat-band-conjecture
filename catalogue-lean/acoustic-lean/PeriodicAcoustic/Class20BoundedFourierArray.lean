import PeriodicAcoustic.Class20CappedDistanceWeight
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Absolute summation of the weighted shift envelopes bounds the
actual Fourier operator on square-summable coefficients. -/

noncomputable section

open Set
open scoped ENNReal

namespace PeriodicAcoustic.Class20

variable {Γ : Type*}

abbrev FourierCoefficients (Γ : Type*) := lp (fun _ : Γ => ℂ) 2

private theorem FourierCoefficients_summable (f : FourierCoefficients Γ) :
    Summable (fun n => ‖f n‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp f.property

private theorem FourierCoefficients_norm_sq (f : FourierCoefficients Γ) :
    ‖f‖^2 = ∑' n, ‖f n‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) f

section Additive

variable [AddCommGroup Γ]

private def FourierShiftValue (g : Γ) (w : Γ → ℂ) (C : ℝ)
    (hW : ∀ n, ‖w n‖ ≤ C) (f : FourierCoefficients Γ) : FourierCoefficients Γ := by
  let v (n : Γ) := w n*f (n-g)
  have hReindex : Function.Injective (fun n : Γ => n-g) :=
    fun _ _ h => add_right_cancel (by simpa only [sub_eq_add_neg] using h)
  have hSum := (FourierCoefficients_summable f).comp_injective hReindex
  refine ⟨v,memℓp_gen ?_⟩
  have hv : Summable (fun n => ‖v n‖^2) := (hSum.mul_left (C^2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun n => by
      dsimp only [v,Function.comp_def]
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hW _) 2) (sq_nonneg _)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hv

private theorem FourierShiftValue_apply (g : Γ) (w : Γ → ℂ) (C : ℝ)
    (hW : ∀ n, ‖w n‖ ≤ C) (f : FourierCoefficients Γ) (n : Γ) :
    FourierShiftValue g w C hW f n = w n*f (n-g) := rfl

private theorem FourierShiftValue_norm_le (g : Γ) (w : Γ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hW : ∀ n, ‖w n‖ ≤ C) (f : FourierCoefficients Γ) :
    ‖FourierShiftValue g w C hW f‖ ≤ C*‖f‖ := by
  let v := FourierShiftValue g w C hW f
  have hReindex : Function.Injective (fun n : Γ => n-g) :=
    fun _ _ h => add_right_cancel (by simpa only [sub_eq_add_neg] using h)
  have hSum := (FourierCoefficients_summable f).comp_injective hReindex
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  calc
    ‖v‖^2 = ∑' n, ‖v n‖^2 := FourierCoefficients_norm_sq v
    _ ≤ ∑' n, C^2*‖f (n-g)‖^2 := by
      apply (FourierCoefficients_summable v).tsum_le_tsum _ (hSum.mul_left _)
      intro n
      change ‖w n*f (n-g)‖^2 ≤ C^2*‖f (n-g)‖^2
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hW n) 2) (sq_nonneg _)
    _ = (C*‖f‖)^2 := by
      rw [tsum_mul_left,mul_pow,FourierCoefficients_norm_sq f]
      congr 1
      have he := (Equiv.addRight (-g)).tsum_eq (fun n : Γ => ‖f n‖^2)
      change (∑' n : Γ, ‖f (n + -g)‖^2) = _ at he
      simpa only [sub_eq_add_neg] using he

/-- The actual bounded operator for one scalar Fourier shift. -/
def boundedFourierShift (g : Γ) (w : Γ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hW : ∀ n, ‖w n‖ ≤ C) :
    FourierCoefficients Γ →L[ℂ] FourierCoefficients Γ := by
  let F : FourierCoefficients Γ →ₗ[ℂ] FourierCoefficients Γ :=
    { toFun := FourierShiftValue g w C hW
      map_add' := fun f u => by
        apply lp.ext
        funext n
        simp only [FourierShiftValue_apply,lp.coeFn_add,Pi.add_apply,mul_add]
      map_smul' := fun z f => by
        apply lp.ext
        funext n
        simp only [FourierShiftValue_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }
  exact F.mkContinuous C (FourierShiftValue_norm_le g w C hC hW)

theorem boundedFourierShift_apply (g : Γ) (w : Γ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hW : ∀ n, ‖w n‖ ≤ C) (f : FourierCoefficients Γ) (n : Γ) :
    boundedFourierShift g w C hC hW f n = w n*f (n-g) := rfl

theorem norm_boundedFourierShift_le (g : Γ) (w : Γ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hW : ∀ n, ‖w n‖ ≤ C) :
    ‖boundedFourierShift g w C hC hW‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (FourierShiftValue_norm_le g w C hC hW)

/-- Summable scalar envelopes give a norm-convergent Fourier shift
array and a matching operator-norm bound. -/
theorem summable_fourierShiftArray (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    (hM : ∀ g, 0 ≤ M g) (hA : ∀ n g, ‖A n g‖ ≤ M g) (hSum : Summable M) :
    let T := fun g => boundedFourierShift g (fun n => A n g) (M g) (hM g) (fun n => hA n g)
    Summable T ∧ ‖∑' g, T g‖ ≤ ∑' g, M g := by
  intro T
  have hNorm (g : Γ) : ‖T g‖ ≤ M g := norm_boundedFourierShift_le _ _ _ _ _
  have hS : Summable (fun g => ‖T g‖) := hSum.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm
  exact ⟨hS.of_norm, (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum hNorm hSum)⟩

private def fourierCoefficientEval (n : Γ) : FourierCoefficients Γ →L[ℂ] ℂ := by
  let L : FourierCoefficients Γ →ₗ[ℂ] ℂ :=
    { toFun := fun f => f n
      map_add' := fun f u => by simp only [lp.coeFn_add,Pi.add_apply]
      map_smul' := fun z f => by simp only [lp.coeFn_smul,Pi.smul_apply,RingHom.id_apply] }
  exact L.mkContinuous 1 (fun f => by
    change ‖f n‖ ≤ 1*‖f‖
    simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f n)

/-- Evaluation of the operator sum gives the exact infinite Fourier
array formula at each mode. -/
theorem fourierShiftArray_apply (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    (hM : ∀ g, 0 ≤ M g) (hA : ∀ n g, ‖A n g‖ ≤ M g) (hSum : Summable M)
    (f : FourierCoefficients Γ) (n : Γ) :
    let T := fun g => boundedFourierShift g (fun n => A n g) (M g) (hM g) (fun n => hA n g)
    (∑' g, T g) f n = ∑' g, A n g*f (n-g) := by
  intro T
  let L := (fourierCoefficientEval n).comp (ContinuousLinearMap.apply ℂ (FourierCoefficients Γ) f)
  change L (∑' g, T g) = _
  rw [L.map_tsum (summable_fourierShiftArray A M hM hA hSum).1]
  congr 1

end Additive

/-- The same summable array estimate holds after conjugation by every
capped exponential weight, in the correspondingly smaller width. -/
theorem summable_weightedFourierShiftArray [NormedAddCommGroup Γ]
    (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    (hM : ∀ g, 0 ≤ M g) (hA : ∀ n g, ‖A n g‖ ≤ M g)
    (S : Set Γ) {w : ℝ} (hw : 0 ≤ w) (cap : ℝ)
    (hSum : Summable (fun g => Real.exp (w*‖g‖)*M g)) :
    let T := fun g => boundedFourierShift g
      (fun n => ((cappedDistanceWeight S w cap n/
        cappedDistanceWeight S w cap (n-g) : ℝ) : ℂ)*A n g)
      (Real.exp (w*‖g‖)*M g) (mul_nonneg (Real.exp_pos _).le (hM g))
      (fun n => by
        have hx := norm_weightedFourierEntry_le S hw cap n (n-g) (A n g)
        rw [dist_eq_norm,sub_sub_cancel] at hx
        exact hx.trans (mul_le_mul_of_nonneg_left (hA n g) (Real.exp_pos _).le))
    Summable T ∧ ‖∑' g, T g‖ ≤ ∑' g, Real.exp (w*‖g‖)*M g := by
  intro T
  exact summable_fourierShiftArray _ _ _ _ hSum

end PeriodicAcoustic.Class20
