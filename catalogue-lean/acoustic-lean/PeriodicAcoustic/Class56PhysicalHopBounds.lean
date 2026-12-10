import PeriodicAcoustic.Class56CorrectedCrossing
import PeriodicAcoustic.Class56BlockRowNorm

/-! Normalized hop operators and the sharp literal axial slice bounds
used by the retained and omitted physical row matrices. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

def normalizedPhysicalAxialHop (α : Cell → ℝ) (hα : Continuous α) (r m : ℤ) :
    CellL2 →L[ℂ] CellL2 :=
  (shiftedAxialMomentum r*shiftedAxialMomentum m) •
    (axialL2Projection r).comp ((axialProfileMultiplier α hα).comp (axialL2Projection m))

private def sourceAxialShift : ℂ := (Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I

theorem normalizedPhysicalAxialHop_eq_scaled (α : Cell → ℝ) (hα : Continuous α) (r m : ℤ) :
    normalizedPhysicalAxialHop α hα r m =
      ((physicalScale:ℂ)⁻¹) • finiteAxialHop α hα sourceAxialShift r m := by
  simp only [normalizedPhysicalAxialHop,finiteAxialHop,smul_smul]
  congr 1
  unfold physicalScale axialHopMomentum sourceAxialShift shiftedAxialMomentum
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hπ]
  ring

theorem normalizedPhysicalAxialHop_localized (α : Cell → ℝ) (hα : Continuous α) (r m : ℤ) :
    (axialL2Projection r).comp ((normalizedPhysicalAxialHop α hα r m).comp (axialL2Projection m)) =
      normalizedPhysicalAxialHop α hα r m := by
  ext f : 1
  simp only [normalizedPhysicalAxialHop,ContinuousLinearMap.comp_apply,smul_apply,map_smul,
    axialL2Projection_idempotent]

private theorem axialL2Projection_supported_row (r : ℤ) (f : CellL2) :
    AxialL2SupportedOn ({r}:Set ℤ) (axialL2Projection r f) := by
  intro n hn
  exact (axialL2Projection_coeff r f n).trans (ite_eq_right (show n 0 ≠ r from hn))

theorem normalizedPhysicalAxialHop_norm_le_of_slice (α : Cell → ℝ) (hα : Continuous α)
    (a : ℤ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hSlice : ∀ y j, ‖axialSliceFourierCoeff α y j‖ ≤ a j) (r m : ℤ) :
    ‖normalizedPhysicalAxialHop α hα r m‖ ≤
      ‖shiftedAxialMomentum r‖*‖shiftedAxialMomentum m‖*a (r-m) := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (ha _))
  intro f g hf hg
  rw [inner_re_symm, RCLike.re_eq_complex_re]
  change (inner ℂ g (normalizedPhysicalAxialHop α hα r m f)).re ≤ _
  simp only [normalizedPhysicalAxialHop,smul_apply,ContinuousLinearMap.comp_apply,inner_smul_right]
  rw [← axialL2Projection_inner]
  have hPair := axialProfileMultiplier_inner_le_axialSliceEnvelope α hα a hSlice
    (axialL2Projection_supported_row r g) (axialL2Projection_supported_row m f)
  have hg' : ‖axialL2Projection r g‖ ≤ 1 := (axialL2Projection_norm_le r g).trans hg.le
  have hf' : ‖axialL2Projection m f‖ ≤ 1 := (axialL2Projection_norm_le m f).trans hf.le
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ a (r-m)*‖axialL2Projection r g‖*‖axialL2Projection m f‖ := hPair
    _ ≤ a (r-m)*1*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg' (ha _)) hf' (norm_nonneg _) (mul_nonneg (ha _) zero_le_one)
    _ = _ := by simp

def axialSliceCap (firstCap : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 23/10 else if n.natAbs = 1 then firstCap else if n.natAbs = 2 then 49/100 else 0

theorem axialSliceCap_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℤ) : 0 ≤ axialSliceCap A n := by
  unfold axialSliceCap
  split_ifs <;> positivity

private theorem twoHarmonic_axialSliceCap (B : TransverseCell → ℂ) {A : ℝ}
    (hB : ∀ y, ‖B y‖ ≤ A) (y : TransverseCell) (n : ℤ) :
    ‖axialSliceFourierCoeff (Class48.twoHarmonicProfile axialAverage B secondAxialHarmonic) y n‖ ≤
      axialSliceCap A n := by
  rw [Class48.axialSliceFourierCoeff_twoHarmonicProfile]
  by_cases h0 : n = 0
  · subst n
    have h := axialAverage_bounds y
    have hn : 0 ≤ axialAverage y := zero_le_one.trans h.1
    norm_num [axialSliceCap,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact h.2
  · by_cases h1 : n = 1
    · subst n
      simpa [axialSliceCap] using hB y
    · by_cases hm1 : n = -1
      · subst n
        simpa [axialSliceCap] using hB y
      · by_cases h2 : n = 2
        · subst n
          simpa [axialSliceCap] using (secondAxialHarmonic_norm y).le
        · by_cases hm2 : n = -2
          · subst n
            simpa [axialSliceCap] using (secondAxialHarmonic_norm y).le
          · have hA1 : n.natAbs ≠ 1 := by omega
            have hA2 : n.natAbs ≠ 2 := by omega
            simp [axialSliceCap,h0,h1,hm1,h2,hm2,hA1,hA2]

theorem alpha_axialSliceCap (y : TransverseCell) (n : ℤ) :
    ‖axialSliceFourierCoeff alpha y n‖ ≤ axialSliceCap (1/2) n := by
  rw [alpha_eq_twoHarmonicProfile]
  exact twoHarmonic_axialSliceCap _ firstAxialHarmonic_norm_le y n

theorem correctedFirstAxialHarmonic_norm_le (y : TransverseCell) :
    ‖correctedFirstAxialHarmonic y‖ ≤ 23/40 := by
  unfold correctedFirstAxialHarmonic
  refine (norm_add_le _ _).trans ?_
  have h := firstAxialHarmonic_norm_le y
  have hC : ‖(3/40:ℂ)‖ = (3/40:ℝ) := by norm_num [norm_div]
  rw [hC]
  linarith only [h]

theorem crossingProfile_axialSliceCap (y : TransverseCell) (n : ℤ) :
    ‖axialSliceFourierCoeff crossingProfile y n‖ ≤ axialSliceCap (23/40) n :=
  twoHarmonic_axialSliceCap _ correctedFirstAxialHarmonic_norm_le y n

theorem normalizedLiteralHop_norm (r m : ℤ) :
    ‖normalizedPhysicalAxialHop alpha rawSign_alpha_continuous r m‖ ≤
      ‖shiftedAxialMomentum r‖*‖shiftedAxialMomentum m‖*axialSliceCap (1/2) (r-m) :=
  normalizedPhysicalAxialHop_norm_le_of_slice _ _ _ (axialSliceCap_nonneg (by norm_num)) alpha_axialSliceCap r m

theorem normalizedCorrectedHop_norm (r m : ℤ) :
    ‖normalizedPhysicalAxialHop crossingProfile crossingProfile_continuous r m‖ ≤
      ‖shiftedAxialMomentum r‖*‖shiftedAxialMomentum m‖*axialSliceCap (23/40) (r-m) :=
  normalizedPhysicalAxialHop_norm_le_of_slice _ _ _ (axialSliceCap_nonneg (by norm_num)) crossingProfile_axialSliceCap r m

end PeriodicAcoustic.Class56
