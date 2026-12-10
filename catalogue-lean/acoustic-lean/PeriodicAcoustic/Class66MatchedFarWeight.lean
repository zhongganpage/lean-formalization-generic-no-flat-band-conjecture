import PeriodicAcoustic.Class66MatchedLocalization
import PeriodicAcoustic.Class37AxialWeightedMass

/-! A constant half-floor of the axial coefficient reserves a weighted
exterior bound for absorbing the matched perturbation. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class66

open Class37 Class60

attribute [local instance] circleHaarMeasureSpace

def axialFloorSubtract (A : TrigTensor) (d : ℝ) : TrigTensor where
  frequencies := A.frequencies
  background i j := A.background i j - if i = 0 ∧ j = 0 then d else 0
  amplitude := A.amplitude
  background_symm := fun i j => by
    rw [A.background_symm i j]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi,hj]
  amplitude_symm := A.amplitude_symm

theorem axialFloorSubtract_field (A : TrigTensor) (d : ℝ) (x : Cell) :
    (axialFloorSubtract A d).field x 0 0 = A.field x 0 0-d := by
  simp [axialFloorSubtract,TrigTensor.field]
  ring

private theorem axialFloorSubtract_coefficient (A : TrigTensor) (d : ℝ) (g : Index) :
    (axialFloorSubtract A d).coefficient g 0 0 =
      A.coefficient g 0 0 - if g = 0 then (d : ℂ) else 0 := by
  by_cases h : g = 0
  · simp [axialFloorSubtract,TrigTensor.coefficient,h]
    ring
  · simp [axialFloorSubtract,TrigTensor.coefficient,h]

def weightedFourierAxialMass (a : ℝ) (f : Index → ℂ) : ℝ :=
  ∑' n : Index, |axialMomentum a (n 0)| * ‖f n‖^2

theorem weightedFourierAxialMass_mask_summable (a : ℝ) (u : formGraph 0)
    (ψ : ℝ → ℝ) (hψ : ∀ t, |ψ t| ≤ 1) :
    Summable fun n : Index => |axialMomentum a (n 0)| *
      ‖axialFourierMask ψ (mFourierCoeff (formGraphValue 0 u)) n‖^2 := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let c := (2*Real.pi)⁻¹
  have hDom := ((summable_axialMomentumMass u).mul_left c).add
    ((hasSum_sq_mFourierCoeff (formGraphValue 0 u)).summable.mul_left |a|)
  apply hDom.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  intro n
  have he : c*|axialLabelMomentum (n 0)| = |(n 0 : ℝ)| := by
    rw [axialLabelMomentum,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
    simp only [c,← mul_assoc,inv_mul_cancel₀ (by positivity : (2:ℝ)*Real.pi ≠ 0),one_mul]
  change _ ≤ c*(|axialLabelMomentum (n 0)| * ‖f n‖^2)+|a| * ‖f n‖^2
  rw [← mul_assoc,he,← add_mul]
  exact mul_le_mul (abs_add_le _ _) (pow_le_pow_left₀ (norm_nonneg _)
    (axialFourierMask_norm_le ψ hψ f n) 2) (sq_nonneg _) (by positivity)

private theorem stationarySignedFourierTerm_floor_split (A : TrigTensor) (a θ d : ℝ)
    (hθ : 0 < θ) (f : Index → ℂ) (n g : Index) :
    stationarySignedFourierTerm A a θ f n g =
      stationarySignedFourierTerm (axialFloorSubtract A d) a θ f n g +
        if g = 0 then (2*d) * (|axialMomentum a (n 0)| * ‖f n‖^2) else 0 := by
  by_cases hg : g = 0
  · subst g
    simp only [stationarySignedFourierTerm,sub_zero,ite_true]
    rw [stationarySignedFourierEntry_of_sameSign A a θ hθ n n rfl,
      stationarySignedFourierEntry_of_sameSign _ a θ hθ n n rfl,
      axialFloorSubtract_coefficient,sub_self,ite_eq_left (rfl : (0 : Index) = 0)]
    let z := f n
    let p := |axialMomentum a (n 0)|
    let b := A.coefficient 0 0 0
    have he : conj z * (((p+p : ℝ) : ℂ)*b)*z =
        conj z*(((p+p : ℝ) : ℂ)*(b-(d : ℂ)))*z + ((2*d*p : ℝ) : ℂ)*(z*conj z) := by
      push_cast
      ring
    change (conj z * (((p+p : ℝ) : ℂ)*b)*z).re = _ 
    rw [he,Complex.add_re,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
    change _ + (2*d*p)*‖z‖^2 = _ + (2*d)*(p*‖z‖^2)
    ring
  · unfold stationarySignedFourierTerm stationarySignedFourierEntry
    rw [sub_sub_cancel,axialFloorSubtract_coefficient,ite_eq_right hg,sub_zero,ite_eq_right hg,add_zero]

private theorem stationarySignedFourierForm_floor_split (A : TrigTensor) (a θ d : ℝ)
    (hθ : 0 < θ) (u : formGraph 0) (ψ : ℝ → ℝ) (hψ : ∀ t, |ψ t| ≤ 1) :
    let f := axialFourierMask ψ (mFourierCoeff (formGraphValue 0 u))
    stationarySignedFourierForm A a θ f =
      stationarySignedFourierForm (axialFloorSubtract A d) a θ f + (2*d)*weightedFourierAxialMass a f := by
  let f := axialFourierMask ψ (mFourierCoeff (formGraphValue 0 u))
  let B := axialFloorSubtract A d
  change stationarySignedFourierForm A a θ f = stationarySignedFourierForm B a θ f + _
  have hS : stationaryShifts B = stationaryShifts A := rfl
  change (∑ g ∈ stationaryShifts A, ∑' n : Index, stationarySignedFourierTerm A a θ f n g) =
    (∑ g ∈ stationaryShifts B, ∑' n : Index, stationarySignedFourierTerm B a θ f n g) +
      (2*d)*weightedFourierAxialMass a f
  rw [hS]
  have h0 : (0 : Index) ∈ stationaryShifts A := Finset.mem_insert_self _ _
  rw [show (2*d)*weightedFourierAxialMass a f =
    ∑ g ∈ stationaryShifts A, if g = 0 then (2*d)*weightedFourierAxialMass a f else 0 by simp [h0],
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g = 0
  · subst g
    simp only [ite_true]
    have hB := stationarySignedFourierTerm_mask_summable B a θ hθ.ne' u 0 ψ hψ
    have hM := (weightedFourierAxialMass_mask_summable a u ψ hψ).mul_left (2*d)
    unfold weightedFourierAxialMass
    rw [← tsum_mul_left,← hB.tsum_add hM]
    apply tsum_congr
    intro n
    have h := stationarySignedFourierTerm_floor_split A a θ d hθ f n 0
    rw [ite_eq_left (rfl : (0 : Index) = 0)] at h
    exact h
  · rw [ite_eq_right hg,add_zero]
    apply tsum_congr
    intro n
    exact (stationarySignedFourierTerm_floor_split A a θ d hθ f n g).trans (by simp [B,hg])

/-- Reserving half the material floor gives a linear absolute-momentum
bound on the sine exterior, with the explicit remainder margin. -/
theorem matchedReferenceSignedFourierForm_far_weighted_lower (A : TrigTensor)
    (a θ₀ θ N c : ℝ) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ)
    (hN : |a| < N) (hBand : stationaryAxialBand A + |a| ≤ N)
    (hc : 0 ≤ c) (hMat : ∀ x, c ≤ A.field x 0 0) (u : formGraph 0) :
    let y := axialFourierMask (axialCutoffHigh N) (mFourierCoeff (formGraphValue 0 u))
    let B := axialFloorSubtract A (c/2)
    c*weightedFourierAxialMass a y +
      (c*(N-|a|) - (stationaryShifts B).card *
        (stationaryAxialCoefficientCap B * stationaryAxialBand B^2 / (4*(N-|a|)))) *
        fourierSquareMass y ≤ matchedReferenceSignedFourierForm A a θ₀ θ y := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let y := axialFourierMask (axialCutoffHigh N) f
  let B := axialFloorSubtract A (c/2)
  have hmatB (x : Cell) : c/2 ≤ B.field x 0 0 := by
    rw [axialFloorSubtract_field]
    linarith only [hMat x]
  have hFar := stationarySignedFourierForm_far_lower B a θ₀ N (c/2) hθ₀ hN hBand
    (div_nonneg hc (by norm_num)) hmatB u
  dsimp only
  rw [matchedReferenceSignedFourierForm_high_eq_reference A a θ₀ θ N hθ₀ hθ
    ((abs_nonneg a).trans_lt hN) hBand,
    stationarySignedFourierForm_floor_split A a θ₀ (c/2) hθ₀ u (axialCutoffHigh N)
      (fun _ => Real.abs_sin_le_one _)]
  change c*weightedFourierAxialMass a y + _ ≤ stationarySignedFourierForm B a θ₀ y + (2*(c/2))*_
  linarith only [hFar]

end PeriodicAcoustic.Class66
