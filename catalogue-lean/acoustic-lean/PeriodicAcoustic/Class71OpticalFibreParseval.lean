import PeriodicAcoustic.Class71OpticalFibreMass
import PeriodicAcoustic.Class71OpticalSliceCoefficients

/-! Slice Parseval identifies the axial Fourier vector's squared norm
with the mass of the actual axial circle almost everywhere. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class71

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem opticalSector_norm_ae (f : CellL2) (n : ℤ) :
    ∀ᵐ x ∂(volume : Measure Cell),
      ‖axialL2Projection n f x‖^2 = ‖transverseSectorForcing n f (transversePoint x)‖^2 := by
  let J := axialSectorCharacter n
  let g := transverseSectorForcing n f
  have hF : axialL2Projection n f = charMul J (transverseL2Lift g) := by
    rw [transverseL2Lift_sectorForcing]
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext k
    simp only [mFourierBasis_repr,charMul_coeff,J,sub_neg_eq_add,sub_add_cancel]
  have hChar (x : Cell) : ‖mFourier J x‖ = 1 := by
    change ‖∏ i, fourier (J i) (x i)‖ = 1
    rw [norm_prod]
    simp only [fourier_apply,Circle.norm_coe,Finset.prod_const_one]
  filter_upwards [charMul_ae J (transverseL2Lift g),transverseL2Lift_ae g] with x hx hy
  rw [hF,hx,hy,norm_mul,hChar,one_mul]

private theorem opticalSector_secNormSq_integrable (f : CellL2) (n : ℤ) :
    Integrable (fun y => ‖transverseSectorForcing n f y‖^2) (volume : Measure TransverseCell) := by
  let g := transverseSectorForcing n f
  exact (L2.integrable_inner (𝕜 := ℂ) g g).re.congr
    (Eventually.of_forall fun y => (norm_sq_eq_re_inner (𝕜 := ℂ) (g y)).symm)

private theorem opticalSector_setIntegral (f : CellL2) (n : ℤ)
    {S : Set TransverseCell} (hS : MeasurableSet S) :
    (∫ x in transversePoint ⁻¹' S, ‖axialL2Projection n f x‖^2) =
      ∫ y in S, ‖transverseSectorForcing n f y‖^2 := by
  let p := transversePoint
  let U := p ⁻¹' S
  let g (y : TransverseCell) := ‖transverseSectorForcing n f y‖^2
  have hU : MeasurableSet U := transversePoint_measurePreserving.measurable hS
  have hg := (opticalSector_secNormSq_integrable f n).indicator hS
  have hgm : AEStronglyMeasurable (S.indicator g) (Measure.map p (volume : Measure Cell)) := by
    rw [transversePoint_measurePreserving.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_indicator hU,← integral_indicator hS]
  change (∫ x, U.indicator (fun x => ‖axialL2Projection n f x‖^2) x) = ∫ y, S.indicator g y
  rw [← transversePoint_measurePreserving.map_eq,
    integral_map transversePoint_measurePreserving.measurable.aemeasurable hgm]
  apply integral_congr_ae
  filter_upwards [opticalSector_norm_ae f n] with x hx
  by_cases h : x ∈ U
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show p x ∈ S from h)]
    exact hx
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show p x ∉ S from h)]

private theorem opticalSliceMass_setIntegral_hasSum (f : CellL2)
    {S : Set TransverseCell} (hS : MeasurableSet S) :
    HasSum (fun n : ℤ => ∫ y in S, ‖transverseSectorForcing n f y‖^2)
      (∫ y in S, opticalFibreMass f y) := by
  let U := transversePoint ⁻¹' S
  let b : Cell → ℝ := U.indicator (fun _ => 1)
  let A : Field := fun x _ _ => b x
  have hU : MeasurableSet U := transversePoint_measurePreserving.measurable hS
  have hB : BoundedField A := by
    refine ⟨fun _ _ => (measurable_const.indicator hU).aestronglyMeasurable,1,fun _ _ => ?_⟩
    exact Eventually.of_forall (fun x => by by_cases h : x ∈ U <;> simp [A,b,h])
  have hI : AxiallyInvariant A := by
    apply axiallyInvariant_of_independent
    intro x y h
    have hxy : transversePoint x = transversePoint y := funext (fun j => h j.succ (Fin.succ_ne_zero j))
    change (fun _ _ : Fin 3 => S.indicator (fun _ => (1:ℝ)) (transversePoint x)) =
      fun _ _ : Fin 3 => S.indicator (fun _ => (1:ℝ)) (transversePoint y)
    rw [hxy]
  let T := fieldEntryCLM A hB 0 0
  have hForm (u : CellL2) : (inner ℂ u (T u)).re = ∫ x in U, ‖u x‖^2 := by
    rw [L2.inner_def]
    change RCLike.re (∫ x, inner ℂ (u x) (T u x)) = _
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) u (T u)),← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards [fieldEntryCLM_ae A hB 0 0 u] with x hx
    change (T u) x = (b x : ℂ)*u x at hx
    rw [hx]
    by_cases h : x ∈ U
    · simp only [b,Set.indicator_of_mem h,Complex.ofReal_one,one_mul]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm
    · simp only [b,Set.indicator_of_notMem h,Complex.ofReal_zero,zero_mul,inner_zero_right,RCLike.zero_re]
  have hComm := axialL2Projection_operator_inner_hasSum T
    (fun n u => fieldEntryCLM_commutes_axial A hB hI 0 0 n u) f f
  have hMass := Complex.reCLM.hasSum hComm
  change HasSum (fun n => (inner ℂ (axialL2Projection n f) (T (axialL2Projection n f))).re)
    (inner ℂ f (T f)).re at hMass
  have hN (n : ℤ) : (∫ x in U, ‖axialL2Projection n f x‖^2) =
      ∫ y in S, ‖transverseSectorForcing n f y‖^2 := opticalSector_setIntegral f n hS
  simp only [hForm,hN] at hMass
  simpa only [opticalFibreMass_setIntegral f hS] using hMass

theorem opticalSliceCoefficients_normSq_integrable (f : CellL2) :
    Integrable (fun y : TransverseCell => ‖opticalSliceCoefficients f y‖^2) volume := by
  have hSum : AEMeasurable (fun y : TransverseCell => ∑' n : ℤ, ‖transverseSectorForcing n f y‖^2)
      (volume : Measure TransverseCell) :=
    AEMeasurable.tsum (fun n => (opticalSector_secNormSq_integrable f n).aemeasurable)
  have hEq : (fun y : TransverseCell => ∑' n : ℤ, ‖transverseSectorForcing n f y‖^2) =ᵐ[volume]
      fun y => ‖opticalSliceCoefficients f y‖^2 := by
    filter_upwards [opticalSliceCoefficients_apply_ae f] with y hy
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) (opticalSliceCoefficients f y)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,hy] using h.symm
  have hMeas := hSum.congr hEq
  refine ⟨hMeas.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _)),
    opticalSliceCoefficients_normSq_lintegral]
  exact ENNReal.ofReal_lt_top

theorem opticalFibreMass_eq_sliceCoefficients_ae (f : CellL2) :
    ∀ᵐ y ∂(volume : Measure TransverseCell), opticalFibreMass f y = ‖opticalSliceCoefficients f y‖^2 := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (opticalFibreMass_integrable f) (opticalSliceCoefficients_normSq_integrable f)
  intro S hS _
  have h0 := opticalSliceMass_setIntegral_hasSum f hS
  have hEq : (fun y : TransverseCell => ENNReal.ofReal (‖opticalSliceCoefficients f y‖^2)) =ᵐ[volume]
      fun y => ∑' n : ℤ, ENNReal.ofReal (‖transverseSectorForcing n f y‖^2) := by
    filter_upwards [opticalSliceCoefficients_apply_ae f,opticalSliceFourierMass_ae_summable f]
      with y hMem hSum
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) (opticalSliceCoefficients f y)
    have hh : ‖opticalSliceCoefficients f y‖^2 = ∑' n : ℤ, ‖transverseSectorForcing n f y‖^2 := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,hMem] using h
    rw [hh,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hSum]
  have h (n : ℤ) : (∫⁻ y in S, ENNReal.ofReal (‖transverseSectorForcing n f y‖^2)) =
      ENNReal.ofReal (∫ y in S, ‖transverseSectorForcing n f y‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (opticalSector_secNormSq_integrable f n).integrableOn
      (Eventually.of_forall (fun _ => sq_nonneg _))]
  have hSum :
      (∫⁻ y in S, ENNReal.ofReal (‖opticalSliceCoefficients f y‖^2)) =
        ENNReal.ofReal (∫ y in S, opticalFibreMass f y) := by
    rw [lintegral_congr_ae (ae_restrict_of_ae hEq),
      lintegral_tsum (fun n => (opticalSector_secNormSq_integrable f n).integrableOn.aemeasurable.ennreal_ofReal)]
    simp_rw [h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun _ => sq_nonneg _)) h0.summable,h0.tsum_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (opticalSliceCoefficients_normSq_integrable f).integrableOn
    (Eventually.of_forall (fun _ => sq_nonneg _))] at hSum
  have hMass : 0 ≤ ∫ y in S, opticalFibreMass f y := integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
  have hCoeff : 0 ≤ ∫ y in S, ‖opticalSliceCoefficients f y‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have h := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_ofReal hCoeff,ENNReal.toReal_ofReal hMass] at h
  exact h.symm

end PeriodicAcoustic.Class71

