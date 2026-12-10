import PeriodicAcoustic.Class71OpticalAxialLagOperator
import PeriodicAcoustic.Class37AxialSliceBlock
import PeriodicAcoustic.Class71OpticalAxialSupply
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! The axial Fourier coefficient vector belongs to ℓ² on almost every
transverse slice, and its squared norm integrates to physical mass. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class71

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem opticalTransverseNormSq_integrable (f : TransverseL2) :
    Integrable (fun y => ‖f y‖^2) (volume : Measure TransverseCell) := by
  exact (L2.integrable_inner (𝕜 := ℂ) f f).re.congr
    (Eventually.of_forall (fun y => (norm_sq_eq_re_inner (𝕜 := ℂ) (f y)).symm))

private theorem opticalTransverseNormSq_integral (f : TransverseL2) :
    (∫ y, ‖f y‖^2) = ‖f‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall (fun y => norm_sq_eq_re_inner (𝕜 := ℂ) (f y)))

def opticalSliceFourierMass (f : CellL2) (y : TransverseCell) : ℝ≥0∞ :=
  ∑' n : ℤ, ENNReal.ofReal (‖transverseSectorForcing n f y‖^2)

private theorem opticalSliceFourierMass_aemeasurable (f : CellL2) :
    AEMeasurable (opticalSliceFourierMass f) (volume : Measure TransverseCell) := by
  unfold opticalSliceFourierMass
  exact AEMeasurable.tsum fun n =>
    (((Lp.aestronglyMeasurable (transverseSectorForcing n f)).aemeasurable.norm).pow_const 2).ennreal_ofReal

theorem opticalSliceFourierMass_lintegral (f : CellL2) :
    (∫⁻ y : TransverseCell, opticalSliceFourierMass f y) = ENNReal.ofReal (‖f‖^2) := by
  have hInt (n : ℤ) : (∫⁻ y : TransverseCell, ENNReal.ofReal (‖transverseSectorForcing n f y‖^2)) =
      ENNReal.ofReal (‖axialL2Projection n f‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (opticalTransverseNormSq_integrable _)
      (Eventually.of_forall (fun _ => sq_nonneg _)),opticalTransverseNormSq_integral,
      norm_transverseSectorForcing]
  unfold opticalSliceFourierMass
  rw [lintegral_tsum (fun n =>
    (((Lp.aestronglyMeasurable (transverseSectorForcing n f)).aemeasurable.norm).pow_const 2).ennreal_ofReal)]
  simp_rw [hInt]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (axialL2Projection_norm_hasSum f).summable,
    (axialL2Projection_norm_hasSum f).tsum_eq]

theorem opticalSliceFourierMass_ae_summable (f : CellL2) :
    ∀ᵐ y ∂(volume : Measure TransverseCell), Summable (fun n : ℤ => ‖transverseSectorForcing n f y‖^2) := by
  have hInt : (∫⁻ y : TransverseCell, opticalSliceFourierMass f y) ≠ ⊤ := by
    rw [opticalSliceFourierMass_lintegral]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (opticalSliceFourierMass_aemeasurable f) hInt] with y hy
  let d (n : ℤ) : NNReal := ⟨‖transverseSectorForcing n f y‖^2,sq_nonneg _⟩
  have hform : (∑' n : ℤ, (d n : ℝ≥0∞)) = opticalSliceFourierMass f y := by
    apply tsum_congr
    intro n
    change (d n : ℝ≥0∞) = ENNReal.ofReal ((d n : NNReal) : ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (hform.trans_ne hy.ne)

def opticalSliceCoefficients (f : CellL2) (y : TransverseCell) : OpticalAxialCoefficients := by
  classical
  exact if h : Summable (fun n : ℤ => ‖transverseSectorForcing n f y‖^2) then
    ⟨fun n => transverseSectorForcing n f y,
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h)⟩
  else 0

theorem opticalSliceCoefficients_apply_ae (f : CellL2) :
    ∀ᵐ y ∂(volume : Measure TransverseCell), ∀ n : ℤ,
      opticalSliceCoefficients f y n = transverseSectorForcing n f y := by
  filter_upwards [opticalSliceFourierMass_ae_summable f] with y hy n
  simp only [opticalSliceCoefficients,dite_eq_left hy]

theorem opticalSliceCoefficients_normSq_lintegral (f : CellL2) :
    (∫⁻ y : TransverseCell, ENNReal.ofReal (‖opticalSliceCoefficients f y‖^2)) =
      ENNReal.ofReal (‖f‖^2) := by
  rw [← opticalSliceFourierMass_lintegral]
  apply lintegral_congr_ae
  filter_upwards [opticalSliceFourierMass_ae_summable f,opticalSliceCoefficients_apply_ae f]
    with y hs hY
  have hSq : ‖opticalSliceCoefficients f y‖^2 = ∑' n : ℤ, ‖opticalSliceCoefficients f y n‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) (opticalSliceCoefficients f y)
  simp_rw [hY] at hSq
  rw [hSq,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
  rfl

private theorem optical_axialProfileMultiplier_eq (b : C(Cell,ℝ)) :
    axialProfileMultiplier b b.continuous = realProfileMul b := by
  ext f : 1
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => b x)
    (continuous_boundedField (fun _ _ => b.continuous)) 0 0 f,realProfileMul_ae b f] with x h1 h2
  exact h1.trans h2.symm

private theorem opticalSliceNormSq_eq (f : CellL2) :
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      ‖opticalSliceCoefficients f y‖^2 = ∑' n : ℤ, ‖transverseSectorForcing n f y‖^2 := by
  filter_upwards [opticalSliceCoefficients_apply_ae f] with y hY
  have h : ‖opticalSliceCoefficients f y‖^2 = ∑' n : ℤ, ‖opticalSliceCoefficients f y n‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) (opticalSliceCoefficients f y)
  simpa only [hY] using h

theorem opticalSliceFourierMass_weighted_lintegral
    (b : C(Cell,ℝ)) (B : C(TransverseCell,ℝ)) (hb : AxiallyStationary b)
    (hB : ∀ y, 0 ≤ B y) (hbB : ∀ t y, b (axialCirclePoint t y) = B y) (f : CellL2) :
    (∫⁻ y : TransverseCell, ENNReal.ofReal (B y*‖opticalSliceCoefficients f y‖^2)) =
      ENNReal.ofReal (opticalWeightedMass b f) := by
  let S (n : ℤ) := axialL2Projection n f
  let m (n : ℤ) := opticalWeightedMass b (S n)
  let g (n : ℤ) (y : TransverseCell) := B y*‖transverseSectorForcing n f y‖^2
  have hg (n : ℤ) : Integrable (g n) (volume : Measure TransverseCell) :=
    (opticalTransverseNormSq_integrable (transverseSectorForcing n f)).bdd_mul
      B.continuous.aestronglyMeasurable (Eventually.of_forall B.norm_coe_le_norm)
  have hMass : HasSum m (opticalWeightedMass b f) := by
    have hi := axialL2Projection_operator_inner_hasSum (realProfileMul b)
      (realProfileMul_commutes_axialProjection b hb) f f
    simpa only [m,S,inner_realProfileMul_self,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.hasSum hi
  have hCoeff (y : TransverseCell) : axialSliceFourierCoeff b y 0 = (B y : ℂ) := by
    simp [axialSliceFourierCoeff,fourierCoeff,hbB]
  have hSect (n : ℤ) : transverseSectorForcing n (S n) = transverseSectorForcing n f := by
    simp only [transverseSectorForcing,S,axialL2Projection_idempotent]
  have hPair (n : ℤ) : m n = ∫ y, g n y := by
    have hS : AxialL2SupportedOn ({n} : Set ℤ) (S n) := by
      simpa only [S,one_smul] using smul_axialL2Projection_support f n (1:ℂ)
    have h := axialProfileMultiplier_pair_eq_slice b b.continuous hS hS
    apply Complex.ofReal_injective
    change (opticalWeightedMass b (S n) : ℂ) = _
    rw [← inner_realProfileMul_self,← optical_axialProfileMultiplier_eq,h,← integral_complex_ofReal]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change axialSliceFourierCoeff b y (n-n) *
      (conj (transverseSectorForcing n (S n) y)*transverseSectorForcing n (S n) y) = (g n y : ℂ)
    rw [sub_self,hCoeff,hSect,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    exact (Complex.ofReal_mul _ _).symm
  have hM (n : ℤ) : 0 ≤ m n := by
    rw [hPair]
    exact integral_nonneg (fun y => mul_nonneg (hB y) (sq_nonneg _))
  have hEq : (fun y : TransverseCell => ENNReal.ofReal (B y*‖opticalSliceCoefficients f y‖^2)) =ᵐ[volume]
      fun y => ∑' n : ℤ, ENNReal.ofReal (g n y) := by
    filter_upwards [opticalSliceNormSq_eq f,opticalSliceFourierMass_ae_summable f] with y hy hs
    rw [hy,← tsum_mul_left]
    exact ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hB y) (sq_nonneg _)) (hs.mul_left _)
  rw [lintegral_congr_ae hEq,lintegral_tsum (fun n => (hg n).aemeasurable.ennreal_ofReal)]
  have hn (n : ℤ) : (∫⁻ y, ENNReal.ofReal (g n y)) = ENNReal.ofReal (m n) := by
    rw [hPair,ofReal_integral_eq_lintegral_ofReal (hg n)
      (Eventually.of_forall (fun y => mul_nonneg (hB y) (sq_nonneg _)))]
  simp_rw [hn]
  rw [← ENNReal.ofReal_tsum_of_nonneg hM hMass.summable,hMass.tsum_eq]

end PeriodicAcoustic.Class71

