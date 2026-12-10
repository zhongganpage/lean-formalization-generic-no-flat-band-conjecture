import PeriodicAcoustic.Class38LayeredPhysicalBridgeError

/-! The original-field layered bridge recognition applies to all distinct
axial labels, including the finitely many links for arbitrary axial degree. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem stationaryField_linkedPencil_projected_hop (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    {r m : ℤ} (hrm : r ≠ m) (v u : formGraph 0) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    let Z := ((((2*Real.pi*(r:ℝ) : ℝ) : ℂ)+s)*(((2*Real.pi*(m:ℝ) : ℝ) : ℂ)+s))
    inner ℂ (axialProjection r v) (T (axialProjection m u)) =
      Z * ∫ y : TransverseCell, axialSliceFourierCoeff α y (r-m) *
        (conj (transverseSectorForcing r (formGraphValue 0 v) y) *
          transverseSectorForcing m (formGraphValue 0 u) y) := by
  dsimp only
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s,
    transverseReference_pairing_eq_zero_of_disjoint_axialSupport G c hB E (linkedPhase b c 0)
      (Set.disjoint_singleton.mpr hrm) (axialProjection_supported r v) (axialProjection_supported m u),
    zero_add,axialShiftedMomentum_axialProjection,axialShiftedMomentum_axialProjection,
    map_smul,inner_smul_left,inner_smul_right]
  rw [axialProfileMultiplier_pair_eq_slice α hα (axialProjection_supported r v)
    (axialProjection_supported m u)]
  simp only [map_add,Complex.conj_ofReal,Complex.conj_conj,axialProjection_value,transverseSectorForcing,
    axialL2Projection_idempotent]
  ring

/-- The exact bounded transverse multiplier controls any nonzero axial
hop, with the literal product of its two complex axial momenta. -/
theorem stationaryField_linkedPencil_layered_hop
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {r m : ℤ} (hrm : r ≠ m)
    (A₀ : Field) (hA₀ : BoundedField A₀) (B : UnitAddCircle → ℝ) (hBcont : Continuous B)
    (hentry : ∀ x, A₀ x 1 1 = B (x 2)) (γ : UnitAddCircle → ℂ) (hγ : Continuous γ)
    (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), C u x = γ (x 1)*u x)
    (henv : ∀ y : TransverseCell, axialSliceFourierCoeff α y (r-m) = (B (y 1) : ℂ)*γ (y 0))
    (v u : formGraph 0) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    let Z := ((((2*Real.pi*(r:ℝ) : ℝ) : ℂ)+s)*(((2*Real.pi*(m:ℝ) : ℝ) : ℂ)+s))
    let V := transverseL2Lift (transverseSectorForcing r (formGraphValue 0 v))
    let U := transverseL2Lift (transverseSectorForcing m (formGraphValue 0 u))
    inner ℂ (axialProjection r v) (T (axialProjection m u)) =
      Z * inner ℂ V (fieldEntryCLM A₀ hA₀ 1 1 (C U)) := by
  dsimp only
  rw [stationaryField_linkedPencil_projected_hop α hα G hG b c hA hB E s hrm,
    layeredPhysical_lifted_separable_pairing A₀ hA₀ B hBcont hentry γ hγ C hC]
  simp only [henv]

theorem stationaryField_linkedPencil_layered_hop_error
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {r m : ℤ} (hrm : r ≠ m)
    (A₀ : Field) (hA₀ : BoundedField A₀) (B : UnitAddCircle → ℝ) (hBcont : Continuous B)
    (hentry : ∀ x, A₀ x 1 1 = B (x 2)) (γ : UnitAddCircle → ℂ) (hγ : Continuous γ)
    (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), C u x = γ (x 1)*u x)
    {ε : ℝ} (hε : ∀ y : TransverseCell, ‖axialSliceFourierCoeff α y (r-m)-(B (y 1) : ℂ)*γ (y 0)‖ ≤ ε)
    (v u : formGraph 0) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    let Z := ((((2*Real.pi*(r:ℝ) : ℝ) : ℂ)+s)*(((2*Real.pi*(m:ℝ) : ℝ) : ℂ)+s))
    let V := transverseL2Lift (transverseSectorForcing r (formGraphValue 0 v))
    let U := transverseL2Lift (transverseSectorForcing m (formGraphValue 0 u))
    ‖inner ℂ (axialProjection r v) (T (axialProjection m u)) -
      Z * inner ℂ V (fieldEntryCLM A₀ hA₀ 1 1 (C U))‖ ≤
      (‖Z‖*ε)*‖axialL2Projection r (formGraphValue 0 v)‖*‖axialL2Projection m (formGraphValue 0 u)‖ := by
  dsimp only
  rw [stationaryField_linkedPencil_projected_hop α hα G hG b c hA hB E s hrm,← mul_sub,norm_mul]
  have h := layeredPhysical_lifted_separable_pairing_error A₀ hA₀ B hBcont hentry γ hγ C hC
    (fun y => axialSliceFourierCoeff α y (r-m)) (axialSliceFourierCoeff_continuous α hα (r-m)) hε
    (transverseSectorForcing r (formGraphValue 0 v)) (transverseSectorForcing m (formGraphValue 0 u))
  rw [norm_transverseSectorForcing,norm_transverseSectorForcing] at h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (norm_nonneg _)

end PeriodicAcoustic.Class38
