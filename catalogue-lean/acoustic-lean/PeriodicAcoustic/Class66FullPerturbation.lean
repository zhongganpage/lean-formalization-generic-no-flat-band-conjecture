import PeriodicAcoustic.Class66MatchedAxialGraph
import PeriodicAcoustic.Class66PerturbationBudget
import PeriodicAcoustic.Class37AxialWeightedMass

/-! The weighted perturbation bound on finite axial panels passes to the
whole weak graph. No transverse truncation enters this limit. -/

noncomputable section

open UnitAddTorus Set Filter
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class66

open Class37 Class60

attribute [local instance] circleHaarMeasureSpace

def matchedAxialMomentumMass (a : ℝ) (u : formGraph 0) : ℝ :=
  ∑' n : ℤ, |axialMomentum a n| * ‖axialL2Projection n (formGraphValue 0 u)‖^2

theorem summable_matchedAxialMomentumMass (a : ℝ) (u : formGraph 0) :
    Summable (fun n : ℤ => |axialMomentum a n| * ‖axialL2Projection n (formGraphValue 0 u)‖^2) := by
  let f := formGraphValue 0 u
  let c := (2*Real.pi)⁻¹
  have hDom := ((hasSum_axialLabelWeightedMass u).summable.mul_left c).add
    ((axialL2Projection_norm_hasSum f).summable.mul_left |a|)
  apply hDom.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  intro n
  have he : c * |axialLabelMomentum n| = |(n : ℝ)| := by
    rw [axialLabelMomentum, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
    simp only [c, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2:ℝ)*Real.pi ≠ 0), one_mul]
  change _ ≤ c * (|axialLabelMomentum n| * ‖axialL2Projection n f‖^2) + |a| * ‖axialL2Projection n f‖^2
  rw [← mul_assoc, he, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)

theorem matchedAxialMomentumMass_floor (a c : ℝ) (u : formGraph 0)
    (hFloor : ∀ n : ℤ, c ≤ |axialMomentum a n|) :
    c*‖formGraphValue 0 u‖^2 ≤ matchedAxialMomentumMass a u := by
  let f := formGraphValue 0 u
  have h := (axialL2Projection_norm_hasSum f).summable.mul_left c
  have hle := h.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (hFloor n) (sq_nonneg _))
    (summable_matchedAxialMomentumMass a u)
  rw [tsum_mul_left, (axialL2Projection_norm_hasSum f).tsum_eq] at hle
  exact hle

private theorem axialBandGraphProjection_projection_eq (K : ℕ) (u : formGraph 0)
    (n : ℤ) (hn : |n| ≤ (K : ℤ)) :
    axialL2Projection n (formGraphValue 0 (axialBandGraphProjection K u)) =
      axialL2Projection n (formGraphValue 0 u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext m
  simp only [mFourierBasis_repr,axialL2Projection_coeff]
  by_cases hm : m 0 = n
  · simp only [hm,ite_true]
    rw [axialBandGraphProjection_value_coeff, hm, ite_eq_left hn]
  · simp [hm]

theorem abs_matchedPhysicalSignedAxialForm_le_of_finite (a θ₀ θ K : ℝ)
    (hθ : θ ≠ 0) (hK : 0 ≤ K)
    (T : CellL2 →L[ℂ] CellL2) (hT : IsSelfAdjoint T)
    (hFinite : ∀ (J : Finset ℤ) (f : CellL2),
      |matchedSignedAxialPairing a θ₀ θ J (fun n m => inner ℂ (axialL2Projection n f)
        (T (axialL2Projection m f)))| ≤
        K * ∑ n ∈ J, |axialMomentum a n| * ‖axialL2Projection n f‖^2)
    (u : formGraph 0) :
    |matchedPhysicalSignedAxialForm a θ₀ θ T u| ≤ K * matchedAxialMomentumMass a u := by
  apply le_of_axialBandGraphProjection_le u (matchedPhysicalSignedAxialForm_continuous a θ₀ θ T).abs.continuousAt
    continuousAt_const
  intro N
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let v := axialBandGraphProjection N u
  have hv : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 v) := by
    intro n hn
    change mFourierCoeff (formGraphValue 0 (axialBandGraphProjection N u)) n = 0
    rw [axialBandGraphProjection_value_coeff,
      ite_eq_right (fun h => hn (Finset.mem_Icc.mpr (abs_le.mp h)))]
  change |matchedPhysicalSignedAxialForm a θ₀ θ T v| ≤ K * matchedAxialMomentumMass a u
  rw [matchedPhysicalSignedAxialForm_eq_finite a θ₀ θ hθ T hT J v hv]
  refine (hFinite J (formGraphValue 0 v)).trans (mul_le_mul_of_nonneg_left ?_ hK)
  calc
    _ = ∑ n ∈ J, |axialMomentum a n| * ‖axialL2Projection n (formGraphValue 0 u)‖^2 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hK : |n| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
      rw [axialBandGraphProjection_projection_eq N u n hK]
    _ ≤ _ := (summable_matchedAxialMomentumMass a u).sum_le_tsum J
      (fun n _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))

theorem abs_matchedPhysicalSignedAxialForm_le (a c θ₀ θ : ℝ)
    (hc : 0 < c) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ)
    (hFloor : ∀ n : ℤ, c ≤ |axialMomentum a n|)
    (d : Cell → ℝ) (hd : Continuous d)
    (hS : Summable fun j => matchedLagWeight c θ₀ j * axialSliceEnvelope d hd j) (u : formGraph 0) :
    |matchedPhysicalSignedAxialForm a θ₀ θ (Class43.axialProfileMultiplier d hd) u| ≤
      (∑' j, matchedLagWeight c θ₀ j * axialSliceEnvelope d hd j) * matchedAxialMomentumMass a u := by
  have hBudget₀ : 0 ≤ ∑' j, matchedLagWeight c θ₀ j * axialSliceEnvelope d hd j :=
    tsum_nonneg fun j => mul_nonneg (matchedLagWeight_nonneg hc hθ₀ j) (axialSliceEnvelope_nonneg d hd j)
  exact abs_matchedPhysicalSignedAxialForm_le_of_finite a θ₀ θ _ (hθ₀.trans_le hθ).ne' hBudget₀
    (Class43.axialProfileMultiplier d hd) (Class39.axialProfileMultiplier_isSelfAdjoint d hd)
    (fun J f => abs_matchedSignedAxialPairing_physical_le a c θ₀ θ hc hθ₀ hθ hFloor J d hd f hS) u

theorem abs_dividedSignedPotential_le_matchedAxialMomentumMass
    (a c θ₀ θ : ℝ) (hc : 0 < c) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ)
    (hFloor : ∀ n : ℤ, c ≤ |axialMomentum a n|)
    (W : CellL2 →L[ℂ] CellL2) (u : formGraph 0) :
    |(inner ℂ (formGraphValue 0 (matchedAxialGraphSign a u)) (W (formGraphValue 0 u))).im/θ| ≤
      (‖W‖/(θ₀*c))*matchedAxialMomentumMass a u :=
  abs_dividedSignedPotential_le W (formGraphValue 0 u) _ (matchedAxialGraphSign_value_norm a u).le
    c θ₀ θ _ hc hθ₀ hθ (matchedAxialMomentumMass_floor a c u hFloor)

end PeriodicAcoustic.Class66
