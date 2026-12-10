import PeriodicAcoustic.Class66ReferenceHighEnergy
import PeriodicAcoustic.Class39OpticalMultiplier

/-! The exterior absolute momentum reserve absorbs the matched
material and potential errors in the exact physical kernel test. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class66

open Class39 Class43 Class60

attribute [local instance] circleHaarMeasureSpace

theorem matchedAxialGraphOperator_add (a θ₀ θ : ℝ) (T R : CellL2 →L[ℂ] CellL2) :
    matchedAxialGraphOperator a θ₀ θ (T+R) =
      matchedAxialGraphOperator a θ₀ θ T + matchedAxialGraphOperator a θ₀ θ R := by
  simp only [matchedAxialGraphOperator,ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,smul_add]
  abel

theorem matchedPhysicalSignedAxialForm_add (a θ₀ θ : ℝ) (T R : CellL2 →L[ℂ] CellL2)
    (u : formGraph 0) :
    matchedPhysicalSignedAxialForm a θ₀ θ (T+R) u =
      matchedPhysicalSignedAxialForm a θ₀ θ T u + matchedPhysicalSignedAxialForm a θ₀ θ R u := by
  unfold matchedPhysicalSignedAxialForm
  rw [matchedAxialGraphOperator_add,add_apply,inner_add_right,Complex.add_im,add_div]

/-- A signed high-energy reference estimate yields injectivity of the
actual matched graph pencil once the two weighted errors fit inside
its central and exterior margins. -/
theorem matchedStationaryGraphPencil_injective_of_signed_bounds
    (A : TrigTensor) (α : Cell → ℝ) (hα : Continuous α)
    (hDiff : Continuous (fun x => α x-A.field x 0 0))
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (β : Fin 2 → ℝ) (hA : BoundedField (stationaryField α (fun _ => C) 0))
    (h0 : BoundedField (stationaryField 0 (fun _ => C) 0))
    (E a θ₀ θ N c c₀ δ ε₁ ε₂ : ℝ)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hN : 0 < N) (hc₀ : 0 < c₀)
    (hFloor : ∀ n : ℤ, c₀ ≤ |axialMomentum a n|)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hExterior : ε₁+ε₂ ≤ c) (hCenter : (ε₁+ε₂)*(2*N+|a|) < δ/2)
    (W : CellL2 →L[ℂ] CellL2) (hW : ‖W‖/(θ₀*c₀) ≤ Class56.physicalScale*ε₂)
    (hMaterial : ∀ u : formGraph 0,
      |matchedPhysicalSignedAxialForm a θ₀ θ
        (axialProfileMultiplier (fun x => α x-A.field x 0 0) hDiff) u| ≤
        ε₁*matchedAxialMomentumMass a u)
    (hRef : ∀ u : formGraph 0,
      matchedStationaryGraphPencil α hα (fun _ => C) β 0 hA E a θ₀ θ W u = 0 →
      c*weightedFourierAxialMass a (axialFourierMask (axialCutoffHigh N)
        (mFourierCoeff (formGraphValue 0 u))) + (δ/2)*‖formGraphValue 0 u‖^2 ≤
      matchedPhysicalSignedAxialForm a θ₀ θ
        (axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0)) u) :
    Function.Injective (matchedStationaryGraphPencil α hα (fun _ => C) β 0 hA E a θ₀ θ W) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  let f := formGraphValue 0 u
  let g := mFourierCoeff f
  let U := axialFourierMask (axialCutoffLow N) g
  let V := axialFourierMask (axialCutoffHigh N) g
  let M := matchedAxialMomentumMass a u
  let R := matchedPhysicalSignedAxialForm a θ₀ θ
    (axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0)) u
  let D := matchedPhysicalSignedAxialForm a θ₀ θ (axialProfileMultiplier (fun x => α x-A.field x 0 0) hDiff) u
  let P := (inner ℂ (formGraphValue 0 (matchedAxialGraphSign a u)) (W f)).im/θ
  have hScale := Class56.physicalScale_pos
  have hSplit : axialProfileMultiplier α hα =
      axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0) +
        axialProfileMultiplier (fun x => α x-A.field x 0 0) hDiff := by
    have he : (fun x => A.field x 0 0 + (α x-A.field x 0 0)) = α := by
      funext x
      simp
    have hSum := (A.field_continuous 0 0).add hDiff
    simpa only [he] using axialProfileMultiplier_add _ _ (A.field_continuous 0 0) hDiff hSum
  have hEqual := matchedStationaryGraphPencil_signed_eq α hα (fun _ => C)
    (fun _ => hC) β 0 hA h0 E a θ₀ θ W u
  rw [hu,inner_zero_right,Complex.zero_im,zero_div,hSplit,matchedPhysicalSignedAxialForm_add] at hEqual
  change 0 = Class56.physicalScale*(R+D)+P at hEqual
  have hm : 0 ≤ M := tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hP : -P ≤ Class56.physicalScale*ε₂*M :=
    (neg_le_abs P).trans ((abs_dividedSignedPotential_le_matchedAxialMomentumMass a c₀ θ₀ θ hc₀ hθ₀ hθ
      hFloor W u).trans (mul_le_mul_of_nonneg_right hW hm))
  have hD : -D ≤ ε₁*M := (neg_le_abs D).trans (hMaterial u)
  have hRefBudget : R ≤ (ε₁+ε₂)*M := by
    have hD' := mul_le_mul_of_nonneg_left hD hScale.le
    apply (mul_le_mul_iff_right₀ hScale).mp
    linarith only [hEqual,hP,hD']
  have hRef' : c*weightedFourierAxialMass a V+(δ/2)*‖f‖^2 ≤ R := hRef u hu
  have hPart : M = weightedFourierAxialMass a U+weightedFourierAxialMass a V :=
    weightedFourierAxialMass_localization a N u
  have hMass : fourierSquareMass U ≤ ‖f‖^2 := by
    rw [← fourierSquareMass_coeff f]
    exact axialFourierMask_mass_le _ (fun _ => Real.abs_cos_le_one _) (hasSum_sq_mFourierCoeff f).summable
  have hLow : weightedFourierAxialMass a U ≤ (2*N+|a|)*‖f‖^2 :=
    (weightedFourierAxialMass_low_le a N hN u).trans (mul_le_mul_of_nonneg_left hMass (by positivity))
  have hε : 0 ≤ ε₁+ε₂ := add_nonneg hε₁ hε₂
  have hBound := (hRef'.trans hRefBudget).trans
    (mul_le_mul_of_nonneg_left (hPart.le.trans (add_le_add hLow le_rfl)) hε)
  have hZ := mul_le_mul_of_nonneg_right hExterior
    (show 0 ≤ weightedFourierAxialMass a V from tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  apply formGraph_zero_of_value_zero 0
  by_contra hne
  have hmPos : 0 < ‖f‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  nlinarith only [hBound,hZ,mul_lt_mul_of_pos_right hCenter hmPos]

end PeriodicAcoustic.Class66
