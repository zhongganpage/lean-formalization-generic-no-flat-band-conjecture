import PeriodicAcoustic.Class71OpticalSliceCoefficients
import PeriodicAcoustic.Class36SliceEnvelope
import PeriodicAcoustic.Class37SmoothOuterCross
import PeriodicAcoustic.Class37AxialBandDensity

/-! Each matrix block of an optical multiplier is multiplication by
the literal axial slice Fourier coefficient. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem opticalSliceL2_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem opticalSliceCharMul_add (r : Index) (f g : CellL2) :
    charMul r (f+g) = charMul r f + charMul r g := by
  have hAdd (n : Index) (f g : CellL2) :
      mFourierCoeff (f+g) n = mFourierCoeff f n+mFourierCoeff g n := by
    simpa only [coefficientCLM_apply] using (coefficientCLM n).map_add f g
  apply opticalSliceL2_ext
  intro n
  simp only [hAdd,charMul_coeff]

private theorem opticalSliceCharMul_smul (r : Index) (c : ℂ) (f : CellL2) :
    charMul r (c • f) = c • charMul r f := by
  have hSmul (n : Index) (f : CellL2) :
      mFourierCoeff (c • f) n = c*mFourierCoeff f n := by
    simpa only [coefficientCLM_apply,smul_eq_mul] using (coefficientCLM n).map_smul c f
  apply opticalSliceL2_ext
  intro n
  simp only [hSmul,charMul_coeff]

private theorem opticalSliceCharMul_zero (r : Index) : charMul r (0 : CellL2) = 0 := by
  apply opticalSliceL2_ext
  intro n
  rw [charMul_coeff]
  simp only [← coefficientCLM_apply,map_zero]

private theorem opticalSliceCharMul_cancel (m : Index) (f : CellL2) :
    charMul (-m) (charMul m f) = f := by
  apply opticalSliceL2_ext
  intro n
  rw [charMul_coeff,charMul_coeff,sub_neg_eq_add,add_sub_cancel_right]

private def opticalSectorEmbed (n : ℤ) (v : TransverseL2) : CellL2 :=
  charMul (axialSectorCharacter n) (transverseL2Lift v)

private theorem opticalSectorEmbed_support (n : ℤ) (v : TransverseL2) :
    AxialL2SupportedOn ({n} : Set ℤ) (opticalSectorEmbed n v) := by
  intro j hj
  rw [opticalSectorEmbed,charMul_coeff]
  apply transverseL2Lift_coeff_off_axial_zero
  change j 0 - n ≠ 0
  exact sub_ne_zero.mpr hj

private theorem opticalSectorEmbed_projection (n : ℤ) (v : TransverseL2) :
    axialL2Projection n (opticalSectorEmbed n v) = opticalSectorEmbed n v := by
  apply opticalSliceL2_ext
  intro k
  rw [axialL2Projection_coeff]
  by_cases hk : k 0 = n
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk,opticalSectorEmbed_support n v k hk]

private theorem opticalSectorEmbed_restrict (n : ℤ) (v : TransverseL2) :
    transverseSectorForcing n (opticalSectorEmbed n v) = v := by
  apply transverseL2Lift.injective
  rw [transverseL2Lift_sectorForcing,opticalSectorEmbed_projection,opticalSectorEmbed,opticalSliceCharMul_cancel]

private theorem opticalSectorEmbed_inner (n : ℤ) (v : TransverseL2) (g : CellL2) :
    inner ℂ (opticalSectorEmbed n v) g = inner ℂ v (transverseSectorForcing n g) := by
  calc
    _ = inner ℂ (axialL2Projection n (opticalSectorEmbed n v)) g := by rw [opticalSectorEmbed_projection]
    _ = inner ℂ (opticalSectorEmbed n v) (axialL2Projection n g) := axialL2Projection_inner _ _ _
    _ = inner ℂ (charMul (-axialSectorCharacter n) (opticalSectorEmbed n v))
        (charMul (-axialSectorCharacter n) (axialL2Projection n g)) :=
      (axialGauge_charMul_inner _ _ _).symm
    _ = _ := by
      rw [opticalSectorEmbed,opticalSliceCharMul_cancel,← transverseL2Lift_sectorForcing,
        transverseL2Lift.inner_map_map]

theorem opticalSliceMultiplier_block_ae (b : C(Cell,ℝ)) (f : CellL2) (n m : ℤ) :
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      transverseSectorForcing n (realProfileMul b (axialL2Projection m f)) y =
        axialSliceFourierCoeff b y (n-m)*transverseSectorForcing m f y := by
  let p := axialL2Projection m f
  let w := transverseSectorForcing m f
  let a (y : TransverseCell) := axialSliceFourierCoeff b y (n-m)
  let T := axialProfileMultiplier b b.continuous
  have hTp : T p = realProfileMul b p := by
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae (fun x _ _ => b x)
      (continuous_boundedField (fun _ _ => b.continuous)) 0 0 p,realProfileMul_ae b p]
      with x h1 h2
    exact h1.trans h2.symm
  have hw : transverseSectorForcing m p = w := by
    simp only [w,p,transverseSectorForcing,axialL2Projection_idempotent]
  have hp : AxialL2SupportedOn ({m} : Set ℤ) p := by
    simpa only [p,one_smul] using smul_axialL2Projection_support f m (1:ℂ)
  have ha : Continuous a := axialSliceFourierCoeff_continuous b b.continuous (n-m)
  have hz : MemLp (fun y => a y*w y) 2 volume := by
    apply (Lp.memLp w).of_le_mul (ha.aestronglyMeasurable.mul (Lp.memLp w).1)
      (c := axialSliceEnvelope b b.continuous (n-m))
    apply Eventually.of_forall
    intro y
    change ‖a y*w y‖ ≤ axialSliceEnvelope b b.continuous (n-m)*‖w y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (axialSliceFourierCoeff_norm_le_envelope b b.continuous y _) (norm_nonneg _)
  let z := hz.toLp _
  have hEq : transverseSectorForcing n (T p) = z := by
    apply ext_inner_left ℂ
    intro v
    rw [← opticalSectorEmbed_inner,axialProfileMultiplier_pair_eq_slice b b.continuous
      (opticalSectorEmbed_support n v) hp,opticalSectorEmbed_restrict,hw,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz.coeFn_toLp] with y hy
    change z y = a y*w y at hy
    rw [hy]
    change a y*(conj (v y)*w y) = inner ℂ (v y) (a y*w y)
    simp only [RCLike.inner_apply']
    ring
  rw [← hTp,hEq]
  exact hz.coeFn_toLp

def opticalSectorForcingCLM (n : ℤ) : CellL2 →L[ℂ] TransverseL2 :=
  let L : CellL2 →ₗ[ℂ] TransverseL2 :=
    { toFun := transverseSectorForcing n
      map_add' := by
        intro f g
        apply transverseL2Lift.injective
        simp only [map_add,transverseL2Lift_sectorForcing,opticalSliceCharMul_add]
      map_smul' := by
        intro c f
        apply transverseL2Lift.injective
        simp only [map_smul,transverseL2Lift_sectorForcing,opticalSliceCharMul_smul,RingHom.id_apply] }
  L.mkContinuous 1 (fun f => by
    change ‖transverseSectorForcing n f‖ ≤ 1*‖f‖
    rw [one_mul,norm_transverseSectorForcing]
    exact axialL2Projection_norm_le n f)

theorem opticalSectorForcingCLM_apply (n : ℤ) (f : CellL2) :
    opticalSectorForcingCLM n f = transverseSectorForcing n f := rfl

theorem opticalSliceMultiplier_finite_ae
    (b : C(Cell,ℝ)) (f : CellL2) (J : Finset ℤ) (hf : AxialL2SupportedOn (J : Set ℤ) f)
    (n : ℤ) :
    ∀ᵐ y ∂(volume : Measure TransverseCell), transverseSectorForcing n (realProfileMul b f) y =
      ∑ m ∈ J, axialSliceFourierCoeff b y (n-m)*transverseSectorForcing m f y := by
  let F := (opticalSectorForcingCLM n).comp (realProfileMul b)
  have h : F f = ∑ m ∈ J, F (axialL2Projection m f) := by
    nth_rw 1 [← sum_axialL2Projection_of_support J hf]
    exact map_sum F _ _
  filter_upwards [Lp.coeFn_finsetSum J (fun m => F (axialL2Projection m f)),
    ae_all_iff.mpr (fun m => opticalSliceMultiplier_block_ae b f n m)] with y h1 h2
  change F f y = _
  rw [h,h1,Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ => h2 m

theorem opticalSectorForcing_axialBand (N : ℕ) (n : ℤ) (u : formGraph 0) :
    transverseSectorForcing n (formGraphValue 0 (axialBandGraphProjection N u)) =
      if |n| ≤ (N : ℤ) then transverseSectorForcing n (formGraphValue 0 u) else 0 := by
  apply transverseL2Lift.injective
  rw [transverseL2Lift_sectorForcing]
  by_cases hn : |n| ≤ (N : ℤ)
  · rw [ite_eq_left hn,transverseL2Lift_sectorForcing]
    apply congrArg (charMul (-axialSectorCharacter n))
    apply opticalSliceL2_ext
    intro k
    by_cases hk : k 0 = n
    · simp only [axialL2Projection_coeff,hk,ite_true,axialBandGraphProjection_value_coeff,hn]
    · simp only [axialL2Projection_coeff,hk,ite_false]
  · rw [ite_eq_right hn,map_zero]
    have h : axialL2Projection n (formGraphValue 0 (axialBandGraphProjection N u)) = 0 := by
      apply opticalSliceL2_ext
      intro k
      have hz : mFourierCoeff (0 : CellL2) k = 0 := by rw [← coefficientCLM_apply,map_zero]
      rw [axialL2Projection_coeff,hz]
      by_cases hk : k 0 = n
      · simp only [hk,ite_true,axialBandGraphProjection_value_coeff,hn,ite_false]
      · rw [ite_eq_right hk]
    rw [h,opticalSliceCharMul_zero]

end PeriodicAcoustic.Class71

