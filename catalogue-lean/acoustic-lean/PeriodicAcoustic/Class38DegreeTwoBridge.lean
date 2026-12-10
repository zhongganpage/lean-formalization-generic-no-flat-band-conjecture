import PeriodicAcoustic.Class37AxialSliceBlock

/-! The only cross-sign link in a degree-two axial pencil is the physical
coupling of axial labels `-1` and `1`. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem axialProjection_supported (r : ℤ) (u : formGraph 0) :
    AxialL2SupportedOn ({r} : Set ℤ) (formGraphValue 0 (axialProjection r u)) := by
  intro n hn
  have hn' : n 0 ≠ r := hn
  rw [axialProjection_value_coeff, ite_eq_right hn']

theorem axialProjection_sub_supported {S : Set ℤ} {u : formGraph 0}
    (hu : AxialL2SupportedOn S (formGraphValue 0 u)) (r : ℤ) :
    AxialL2SupportedOn (S \ ({r} : Set ℤ)) (formGraphValue 0 (u-axialProjection r u)) := by
  intro n hn
  rw [map_sub]
  rw [← coefficientCLM_apply n (formGraphValue 0 u - formGraphValue 0 (axialProjection r u)),
    map_sub, coefficientCLM_apply, coefficientCLM_apply, axialProjection_value_coeff]
  by_cases h : n 0 = r
  · rw [ite_eq_left h, sub_self]
  · have hS : n 0 ∉ S := fun hs => hn ⟨hs,h⟩
    rw [ite_eq_right h, hu n hS, sub_zero]

theorem axialShiftedMomentum_axialProjection (r : ℤ) (s : ℂ) (u : formGraph 0) :
    axialShiftedMomentum s (axialProjection r u) =
      (((2*Real.pi*(r : ℝ) : ℝ) : ℂ)+s) • formGraphValue 0 (axialProjection r u) := by
  unfold axialShiftedMomentum
  rw [axialProjection_first_grad]
  simp only [Pi.zero_apply, add_zero, add_smul]

/-- Bounded physical operator obtained by retaining the two crossing blocks. -/
def degreeTwoAxialBridge (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ) : CellL2 →L[ℂ] CellL2 :=
  (-(((2*Real.pi)^2+τ^2 : ℝ) : ℂ)) •
    ((axialL2Projection 1).comp ((axialProfileMultiplier α hα).comp (axialL2Projection (-1))) +
      (axialL2Projection (-1)).comp ((axialProfileMultiplier α hα).comp (axialL2Projection 1)))

private theorem localized_opposite_inner (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    (hdeg : AxialProfileDegree 2 α) {r m : ℤ} {S T : Set ℤ} {v u : formGraph 0}
    (hv : AxialL2SupportedOn S (formGraphValue 0 v)) (hu : AxialL2SupportedOn T (formGraphValue 0 u))
    (hvsep : ∀ i ∈ S \ ({r} : Set ℤ), ∀ j ∈ T, (2 : ℤ) < |i-j|)
    (husep : ∀ i ∈ ({r} : Set ℤ), ∀ j ∈ T \ ({m} : Set ℤ), (2 : ℤ) < |i-j|) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    inner ℂ v (P u) = inner ℂ (axialProjection r v) (P (axialProjection m u)) := by
  dsimp only
  have hv₀ := stationaryField_linkedPencil_eq_zero_of_separated_axialSupport α hα G hG b c hA hB E s hdeg
    (axialProjection_sub_supported hv r) hu hvsep
  have hu₀ := stationaryField_linkedPencil_eq_zero_of_separated_axialSupport α hα G hG b c hA hB E s hdeg
    (axialProjection_supported r v) (axialProjection_sub_supported hu m) husep
  rw [inner_sub_left, sub_eq_zero] at hv₀
  rw [map_sub, inner_sub_right, sub_eq_zero] at hu₀
  exact hv₀.trans hu₀

private theorem linkedPencil_projected_opposite_pair (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    {r m : ℤ} (hrm : r ≠ m) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) (axialProjection m u)) =
      ((((2*Real.pi*(r : ℝ) : ℝ) : ℂ)+s)*(((2*Real.pi*(m : ℝ) : ℝ) : ℂ)+s)) *
      inner ℂ (axialL2Projection r (formGraphValue 0 v))
        (axialProfileMultiplier α hα (axialL2Projection m (formGraphValue 0 u))) := by
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s,
    transverseReference_pairing_eq_zero_of_disjoint_axialSupport G c hB E (linkedPhase b c 0)
      (Set.disjoint_singleton.mpr hrm) (axialProjection_supported r v) (axialProjection_supported m u),
    zero_add, axialShiftedMomentum_axialProjection, axialShiftedMomentum_axialProjection,
    map_smul, inner_smul_left, inner_smul_right]
  simp only [map_add, Complex.conj_ofReal, Complex.conj_conj, axialProjection_value]
  ring

private theorem axialProjection_zero_of_wrong_sign {S : Set ℤ} {f : CellL2}
    (hf : AxialL2SupportedOn S f) {r : ℤ} (hr : r ∉ S) : axialL2Projection r f = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,axialL2Projection_coeff,
    ← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases hn : n 0 = r
  · rw [ite_eq_left hn, hf n (hn.symm ▸ hr)]
  · rw [ite_eq_right hn]

private theorem oppositeMomentumProduct (τ : ℝ) :
    (((2*Real.pi : ℝ) : ℂ)+(τ : ℂ)*Complex.I) * (-((2*Real.pi : ℝ) : ℂ)+(τ : ℂ)*Complex.I) =
      -(((2*Real.pi)^2+τ^2 : ℝ) : ℂ) := by
  push_cast
  linear_combination (τ : ℂ)^2 * Complex.I_sq

/-- The two cross-half weak pairings are represented by the same bounded
bridge on physical values. No angular truncation is imposed. -/
theorem degreeTwoAxialBridge_opposite_pairings (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E τ : ℝ) (hdeg : AxialProfileDegree 2 α)
    {v u : formGraph 0}
    (hv : AxialL2SupportedOn (Ioi (0 : ℤ)) (formGraphValue 0 v))
    (hu : AxialL2SupportedOn (Iio (0 : ℤ)) (formGraphValue 0 u)) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    inner ℂ v (P u) = inner ℂ (formGraphValue 0 v) (degreeTwoAxialBridge α hα τ (formGraphValue 0 u)) ∧
    inner ℂ u (P v) = inner ℂ (formGraphValue 0 u) (degreeTwoAxialBridge α hα τ (formGraphValue 0 v)) := by
  dsimp only
  have hv₀ := axialProjection_zero_of_wrong_sign hv (r := -1) (by norm_num)
  have hu₀ := axialProjection_zero_of_wrong_sign hu (r := 1) (by norm_num)
  constructor
  · rw [localized_opposite_inner α hα G hG b c hA hB E _ hdeg (r := 1) (m := -1) hv hu,
      linkedPencil_projected_opposite_pair α hα G hG b c hA hB E _ (by decide),
      degreeTwoAxialBridge]
    · simp only [smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, hu₀, map_zero, add_zero, inner_smul_right, ← axialL2Projection_inner]
      simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg, Complex.ofReal_neg, oppositeMomentumProduct]
    · intro i hi j hj
      have h := hi.1
      have h' := hi.2
      change 0 < i at h
      change i ≠ 1 at h'
      change j < 0 at hj
      rw [abs_of_nonneg (by omega)]
      omega
    · intro i hi j hj
      change i = 1 at hi
      have h := hj.1
      have h' := hj.2
      change j < 0 at h
      change j ≠ -1 at h'
      rw [abs_of_nonneg (by omega)]
      omega
  · rw [localized_opposite_inner α hα G hG b c hA hB E _ hdeg (r := -1) (m := 1) hu hv,
      linkedPencil_projected_opposite_pair α hα G hG b c hA hB E _ (by decide),
      degreeTwoAxialBridge]
    · simp only [smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, hv₀, map_zero, zero_add, inner_smul_right, ← axialL2Projection_inner]
      have hrev : (-((2*Real.pi : ℝ) : ℂ)+(τ : ℂ)*Complex.I) *
          (((2*Real.pi : ℝ) : ℂ)+(τ : ℂ)*Complex.I) = -(((2*Real.pi)^2+τ^2 : ℝ) : ℂ) := by
        rw [mul_comm, oppositeMomentumProduct]
      simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg, Complex.ofReal_neg, hrev]
    · intro i hi j hj
      have h := hi.1
      have h' := hi.2
      change i < 0 at h
      change i ≠ -1 at h'
      change 0 < j at hj
      rw [abs_of_nonpos (by omega)]
      omega
    · intro i hi j hj
      change i = -1 at hi
      have h := hj.1
      have h' := hj.2
      change 0 < j at h
      change j ≠ 1 at h'
      rw [abs_of_nonpos (by omega)]
      omega

end PeriodicAcoustic.Class38
