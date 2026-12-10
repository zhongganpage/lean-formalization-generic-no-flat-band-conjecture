import PeriodicAcoustic.Class37ExteriorEstimate
import PeriodicAcoustic.Class37SmoothSameSignWeighted
import PeriodicAcoustic.Class37SmoothOuterCrossLimit

/-! The outer weak signed gap from first and second axial moments. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class31 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Select one cutoff using only a positive axial floor and a common
lag envelope for the profiles under consideration. -/
theorem exists_smooth_outer_budget_le (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hFirst : Summable fun j : ℤ => |(j : ℝ)| * e j) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, axialSameSignError N e + (∑' j, axialOuterCrossEnvelope N e j) ≤ a := by
  have h := (tendsto_axialSameSignError e).add (tendsto_tsum_axialOuterCrossEnvelope e he hFirst)
  have h' : Tendsto (fun N => axialSameSignError N e + (∑' j, axialOuterCrossEnvelope N e j)) atTop (𝓝 0) := by
    simpa only [add_zero] using h
  obtain ⟨N,hN⟩ := (h'.eventually (Iio_mem_nhds ha)).exists
  exact ⟨N, (show _ < a from hN).le⟩

/-- The exact signed physical lower bound at height (iτ), valid
without a Fourier degree restriction. -/
theorem stationaryField_outerSign_im_lower_of_lag_envelope
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : ∀ x, a ≤ α x)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hFirst : Summable fun j : ℤ => |(j : ℝ)| * e j)
    (hSecond : Summable fun j : ℤ => |(j : ℝ)|^2 * e j)
    (hT : ∀ (r m : ℤ) {f g : CellL2}, AxialL2SupportedOn ({r} : Set ℤ) f →
      AxialL2SupportedOn ({m} : Set ℤ) g →
        ‖inner ℂ f (axialProfileMultiplier α hα g)‖ ≤ e (r-m)*‖f‖*‖g‖)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {N : ℕ} {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : τ ≤ (N : ℝ)+1)
    (hbudget : 0 ≤ τ*(2*a-axialSameSignError N e) - ∑' j, axialOuterCrossEnvelope N e j)
    {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    let γ := τ*(2*a-axialSameSignError N e) - ∑' j, axialOuterCrossEnvelope N e j
    γ * (2*Real.pi*((N : ℝ)+1)) * ‖formGraphValue 0 u‖^2 ≤
      (inner ℂ (outerAxialSign u) (complexFormPencil (stationaryField α G c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)) u)).im := by
  let T := axialProfileMultiplier α hα
  let v := positiveAxialPart u
  let w := negativeAxialPart u
  let C := ∑' j, axialOuterCrossEnvelope N e j
  let D := 2*a-axialSameSignError N e
  let γ := τ*D-C
  have hFloor := axialProfileMultiplier_floor_of_pointwise hα ha
  have hpos := axial_anticommutator_lower_of_lag_envelope T hFloor e he hSecond hT 1
    (fun _ => natAbs_ge_of_positive_outer) (fun r hr => by rw [one_mul,abs_of_pos (positive_outer_momentum hr)])
    (positiveAxialPart_outerSupport hu)
  have hneg := axial_anticommutator_lower_of_lag_envelope T hFloor e he hSecond hT (-1)
    (fun _ => natAbs_ge_of_negative_outer) (fun r hr => by rw [neg_one_mul,abs_of_neg (negative_outer_momentum hr)])
    (negativeAxialPart_outerSupport hu)
  simp only [one_mul] at hpos
  simp only [neg_one_mul] at hneg
  have hcross := axialRealCrossForm_le_of_lagEnvelope e he hT hτ₀ hτ
    (summable_axialOuterCrossEnvelope e he hFirst N)
    (positiveAxialPart_outerSupport hu) (negativeAxialPart_outerSupport hu)
  have hcrossIm : -(C*(axialMomentumMass v+axialMomentumMass w)) ≤ 2*(axialRealCrossForm T τ v w).im := by
    have hi := (neg_le_abs (axialRealCrossForm T τ v w).im).trans
      (Complex.abs_im_le_norm (axialRealCrossForm T τ v w))
    have hc : ‖axialRealCrossForm T τ v w‖ ≤ C*(axialMomentumMass v+axialMomentumMass w)/2 := hcross
    linarith only [hi,hc]
  have hmass := mul_le_mul_of_nonneg_left
    (axialMomentumMass_lower_of_axialBandGraphProjection_eq_zero hu) hbudget
  rw [axialMomentumMass_outer_parts_add hu] at hmass
  change γ * (2*Real.pi*((N : ℝ)+1)) * ‖formGraphValue 0 u‖^2 ≤ _
  rw [stationaryField_outerSign_im_eq_diagonals_add_cross α hα G hG b c hA hB E τ hu,
    stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ,
    stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ]
  calc
    _ = γ*((2*Real.pi*((N : ℝ)+1))*‖formGraphValue 0 u‖^2) := by ring
    _ ≤ γ*(axialMomentumMass v+axialMomentumMass w) := hmass
    _ = τ*(D*axialMomentumMass v+D*axialMomentumMass w)-C*(axialMomentumMass v+axialMomentumMass w) := by
      dsimp only [γ]
      ring
    _ ≤ τ*(axialAnticommutatorValue T v-axialAnticommutatorValue T w) +
        2*(axialRealCrossForm T τ v w).im := by
      have hd : D*axialMomentumMass v+D*axialMomentumMass w ≤
          axialAnticommutatorValue T v-axialAnticommutatorValue T w :=
        (add_le_add hpos hneg).trans_eq (sub_eq_add_neg _ _).symm
      exact add_le_add (mul_le_mul_of_nonneg_left hd hτ₀) hcrossIm
    _ = _ := by
      unfold axialAnticommutatorValue
      ring

end PeriodicAcoustic.Class37
