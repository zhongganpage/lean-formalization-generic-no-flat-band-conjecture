import PeriodicAcoustic.Class67SeparatedAxialPairing
import PeriodicAcoustic.Class66AxialFourierBudget

/-! Separated axial positivity on finite Fourier panels gives a
positive divided pairing on the full weak graph at large height. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class67

open Class37 Class60 Class66

attribute [local instance] circleHaarMeasureSpace

def axialMultiplierRows (b : Cell → ℝ) (hb : Continuous b) (f : CellL2) (n m : ℤ) : ℂ :=
  inner ℂ (axialL2Projection n f) (Class43.axialProfileMultiplier b hb (axialL2Projection m f))

/-- The two sign compressions of the real first-order axial expression
dominate the absolute momentum by the same positive coefficient. -/
def AxialHalfGap (b : Cell → ℝ) (hb : Continuous b) (a δ : ℝ) : Prop :=
  ∀ (J : Finset ℤ) (f : CellL2) (s : ℝ), s = 1 ∨ s = -1 →
    δ * ∑ n ∈ J.filter (fun n => axialMomentumSign a n = s),
      |axialMomentum a n| * ‖axialL2Projection n f‖^2 ≤
      halfPairing a s J (axialMultiplierRows b hb f)

theorem separatedPairing_mulMomentum_le (b : Cell → ℝ) (hb : Continuous b) (a δ : ℝ)
    (h : AxialHalfGap b hb a δ) (J : Finset ℤ) (f : CellL2) :
    δ * ∑ n ∈ J, |axialMomentum a n| * ‖axialL2Projection n f‖^2 ≤
      separatedPairing a J (axialMultiplierRows b hb f) := by
  let w (n : ℤ) := |axialMomentum a n| * ‖axialL2Projection n f‖^2
  have hmass : (∑ n ∈ J.filter (fun n => axialMomentumSign a n = 1), w n) +
      (∑ n ∈ J.filter (fun n => axialMomentumSign a n = -1), w n) = ∑ n ∈ J, w n := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have he : axialMomentumSign a n = 1 ∨ axialMomentumSign a n = -1 := by
      unfold axialMomentumSign
      split <;> simp
    rcases he with he | he <;> norm_num [he]
  have hh := add_le_add (h J f 1 (.inl rfl)) (h J f (-1) (.inr rfl))
  change δ * (∑ n ∈ J.filter (fun n => axialMomentumSign a n = 1), w n) +
      δ * (∑ n ∈ J.filter (fun n => axialMomentumSign a n = -1), w n) ≤ _ at hh
  rw [← mul_add, hmass] at hh
  rw [separatedPairing_eq_halves]
  exact hh

def oppositeBudget (b : Cell → ℝ) (hb : Continuous b) (θ₀ : ℝ) : ℝ :=
  ∑' j, oppositeLagWeight θ₀ j * axialSliceEnvelope b hb j

theorem oppositeBudget_nonneg (b : Cell → ℝ) (hb : Continuous b) (θ₀ : ℝ) :
    0 ≤ oppositeBudget b hb θ₀ :=
  tsum_nonneg fun j => mul_nonneg (oppositeLagWeight_nonneg _ _) (axialSliceEnvelope_nonneg b hb j)

theorem exists_oppositeBudget_of_smooth (θ₀ : ℝ) (hθ₀ : 0 < θ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : Cell → ℝ) (_hs : SmoothPeriodicScalar (fun x => (b x : ℂ)))
      (hb : Continuous b) (D : ℝ), 0 ≤ D → (∀ x, |b x| ≤ D) →
      (∀ x, |(realCoordinateDeriv 0)^[4] b x| ≤ D) →
      Summable (fun j => oppositeLagWeight θ₀ j * axialSliceEnvelope b hb j) ∧
        oppositeBudget b hb θ₀ ≤ K * D := by
  obtain ⟨K, hK, h⟩ := exists_axialSliceEnvelope_weighted_budget 1 θ₀ zero_lt_one hθ₀
  refine ⟨θ₀ * K, mul_nonneg hθ₀.le hK, ?_⟩
  intro b hs hb D hD hD₀ hD₄
  obtain ⟨hS, hBudget⟩ := h b hs hb D hD hD₀ hD₄
  have hDom (j : ℤ) :
      oppositeLagWeight θ₀ j * axialSliceEnvelope b hb j ≤
        θ₀ * (matchedLagWeight 1 θ₀ j * axialSliceEnvelope b hb j) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (axialSliceEnvelope_nonneg b hb j)
    unfold oppositeLagWeight matchedLagWeight
    rw [div_one, mul_one, mul_add, mul_div_cancel₀ _ hθ₀.ne', sq_abs]
    exact le_add_of_nonneg_left (by positivity)
  have hClose : Summable (fun j => oppositeLagWeight θ₀ j * axialSliceEnvelope b hb j) :=
    (hS.mul_left θ₀).of_nonneg_of_le
      (fun j => mul_nonneg (oppositeLagWeight_nonneg _ _) (axialSliceEnvelope_nonneg b hb j)) hDom
  refine ⟨hClose, (hClose.tsum_le_tsum hDom (hS.mul_left θ₀)).trans ?_⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left hBudget hθ₀.le

private theorem finiteAxial_mass (J : Finset ℤ) (f : CellL2)
    (hf : AxialL2SupportedOn (J : Set ℤ) f) :
    (∑ n ∈ J, ‖axialL2Projection n f‖^2) = ‖f‖^2 := by
  rw [← (axialL2Projection_norm_hasSum f).tsum_eq, tsum_eq_sum (s := J)]
  intro n hn
  have he : axialL2Projection n f = 0 := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext k
    simp only [mFourierBasis_repr, axialL2Projection_coeff, map_zero]
    by_cases h : k 0 = n
    · rw [ite_eq_left h]
      exact hf k (h.symm ▸ hn)
    · exact ite_eq_right h
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem matchedPhysicalSignedAxialForm_lower
    (b : Cell → ℝ) (hb : Continuous b) (a c δ θ₀ θ : ℝ)
    (hδ : 0 ≤ δ) (hθ : 0 < θ) (hFloor : ∀ n : ℤ, c ≤ |axialMomentum a n|)
    (hHalf : AxialHalfGap b hb a δ)
    (hS : Summable (fun j => oppositeLagWeight θ₀ j * axialSliceEnvelope b hb j)) (u : formGraph 0) :
    (δ * c - oppositeBudget b hb θ₀ / θ) * ‖formGraphValue 0 u‖^2 ≤
      matchedPhysicalSignedAxialForm a θ₀ θ (Class43.axialProfileMultiplier b hb) u := by
  apply le_of_axialBandGraphProjection_le u
    (continuous_const.mul ((formGraphValue 0).continuous.norm.pow 2)).continuousAt
    (matchedPhysicalSignedAxialForm_continuous a θ₀ θ _).continuousAt
  intro N
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let v := axialBandGraphProjection N u
  let f := formGraphValue 0 v
  have hv : AxialL2SupportedOn (J : Set ℤ) f := by
    intro n hn
    change mFourierCoeff (formGraphValue 0 (axialBandGraphProjection N u)) n = 0
    rw [axialBandGraphProjection_value_coeff,
      ite_eq_right (fun h => hn (Finset.mem_Icc.mpr (abs_le.mp h)))]
  change (δ * c - oppositeBudget b hb θ₀ / θ) * ‖f‖^2 ≤
    matchedPhysicalSignedAxialForm a θ₀ θ (Class43.axialProfileMultiplier b hb) v
  rw [matchedPhysicalSignedAxialForm_eq_finite a θ₀ θ hθ.ne' _
      (Class39.axialProfileMultiplier_isSelfAdjoint b hb) J v hv]
  change _ ≤ matchedSignedAxialPairing a θ₀ θ J (axialMultiplierRows b hb f)
  have hRows (n m : ℤ) : ‖axialMultiplierRows b hb f n m‖ ≤
      axialSliceEnvelope b hb (n - m) * ‖axialL2Projection n f‖ * ‖axialL2Projection m f‖ :=
    axialProfileMultiplier_inner_le_axialSliceSup b hb
      (by simpa only [one_smul] using smul_axialL2Projection_support f n (1 : ℂ))
      (by simpa only [one_smul] using smul_axialL2Projection_support f m (1 : ℂ))
  have hCross := abs_matchedPairing_sub_separated_le a θ₀ θ hθ J (axialMultiplierRows b hb f)
    (fun n => ‖axialL2Projection n f‖) _ (axialSliceEnvelope_nonneg b hb) hS hRows
  change |_ - _| ≤ (oppositeBudget b hb θ₀ / θ) * ∑ n ∈ J, ‖axialL2Projection n f‖^2 at hCross
  rw [finiteAxial_mass J f hv] at hCross
  have hGap := separatedPairing_mulMomentum_le b hb a δ hHalf J f
  have hMass : c * ‖f‖^2 ≤ ∑ n ∈ J, |axialMomentum a n| * ‖axialL2Projection n f‖^2 := by
    rw [← finiteAxial_mass J f hv, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hFloor n) (sq_nonneg _)
  have hp := (mul_le_mul_of_nonneg_left hMass hδ).trans hGap
  have hLow := (abs_le.mp hCross).1
  linarith only [hp, hLow]

end PeriodicAcoustic.Class67
