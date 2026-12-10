import PeriodicAcoustic.Class39HalfShiftSign
import PeriodicAcoustic.Class39OpticalFamilyCriterion

/-! The exact signed imaginary coefficient of a pair of physical axial
rows at the half-shifted complex phase. -/

noncomputable section

open Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class48

open Class31 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The coefficient of an axial pair in the signed imaginary form. -/
def signedRowFactor (σ σ' p q τ : ℝ) : ℂ :=
  ((σ:ℂ)*((p:ℂ)+(τ:ℂ)*Complex.I)*((q:ℂ)+(τ:ℂ)*Complex.I)-
    (σ':ℂ)*conj (((p:ℂ)+(τ:ℂ)*Complex.I)*((q:ℂ)+(τ:ℂ)*Complex.I)))/(2*Complex.I)

theorem signedRowFactor_eq (σ σ' p q τ : ℝ) :
    signedRowFactor σ σ' p q τ =
      (((σ+σ')/2*τ*(p+q) : ℝ):ℂ) + Complex.I*(((σ'-σ)/2*(p*q-τ^2) : ℝ):ℂ) := by
  unfold signedRowFactor
  apply (div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).mpr
  simp only [map_mul,map_add,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,pow_two] <;> ring

theorem signedRowFactor_sameSign (σ p q τ : ℝ) :
    signedRowFactor σ σ p q τ = ((σ*τ*(p+q) : ℝ):ℂ) := by
  rw [signedRowFactor_eq]
  push_cast
  ring

theorem signedRowFactor_opposingSign (σ p q τ : ℝ) :
    signedRowFactor σ (-σ) p q τ = Complex.I*((σ*(τ^2-p*q) : ℝ):ℂ) := by
  rw [signedRowFactor_eq]
  push_cast
  ring

/-- The real momentum of an axial row at the half-shifted phase. -/
def halfShiftRowMomentum (n : ℤ) : ℝ := 2*Real.pi*(n:ℝ)+Real.pi

private theorem linked_halfShiftRowPairing
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E τ : ℝ)
    (r m : ℤ) (h : r ≠ m) (v u : formGraph 0) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((Real.pi:ℂ)+(τ:ℂ)*Complex.I))
    let p := halfShiftRowMomentum r
    let q := halfShiftRowMomentum m
    let φ := formGraphValue 0 (axialProjection r v)
    let ψ := formGraphValue 0 (axialProjection m u)
    inner ℂ (axialProjection r v) (P (axialProjection m u)) =
      ((p:ℂ)+(τ:ℂ)*Complex.I)*((q:ℂ)+(τ:ℂ)*Complex.I)*
        inner ℂ φ (axialProfileMultiplier α hα ψ) := by
  dsimp only
  have hDisj : Disjoint ({r} : Set ℤ) {m} := by simpa only [Set.disjoint_singleton] using h
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E,
    transverseReference_pairing_eq_zero_of_disjoint_axialSupport G c hB E _ hDisj
      (axialProjection_supported r v) (axialProjection_supported m u),zero_add,
    axialShiftedMomentum_axialProjection,axialShiftedMomentum_axialProjection,
    map_smul,inner_smul_left,inner_smul_right]
  simp only [halfShiftRowMomentum,map_add,Complex.conj_ofReal,Complex.conj_conj]
  push_cast
  ring

/-- The off-diagonal entry of the signed imaginary physical weak form
is the scalar row factor times the exact material multiplier entry. -/
theorem linked_halfShiftRow_signed_offDiagonal
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E τ : ℝ)
    (r m : ℤ) (h : r ≠ m) (v u : formGraph 0) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((Real.pi:ℂ)+(τ:ℂ)*Complex.I))
    let σ := halfShiftSign r
    let σ' := halfShiftSign m
    let p := halfShiftRowMomentum r
    let q := halfShiftRowMomentum m
    let φ := formGraphValue 0 (axialProjection r v)
    let ψ := formGraphValue 0 (axialProjection m u)
    (((σ:ℂ)*inner ℂ (axialProjection r v) (P (axialProjection m u)))-
      (σ':ℂ)*conj (inner ℂ (axialProjection m u) (P (axialProjection r v))))/(2*Complex.I) =
        signedRowFactor σ σ' p q τ * inner ℂ φ (axialProfileMultiplier α hα ψ) := by
  dsimp only
  rw [linked_halfShiftRowPairing α hα G hG b c hA hB E τ r m h v u,
    linked_halfShiftRowPairing α hα G hG b c hA hB E τ m r h.symm u v]
  let φ := formGraphValue 0 (axialProjection r v)
  let ψ := formGraphValue 0 (axialProjection m u)
  let M := axialProfileMultiplier α hα
  have hM := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (axialProfileMultiplier_isSelfAdjoint α hα)
  have hSwap : conj (inner ℂ ψ (M φ)) = inner ℂ φ (M ψ) := by
    rw [inner_conj_symm]
    exact hM φ ψ
  dsimp only [φ,ψ,M] at hSwap
  unfold signedRowFactor
  simp only [map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,hSwap]
  field_simp [Complex.I_ne_zero]

end PeriodicAcoustic.Class48
