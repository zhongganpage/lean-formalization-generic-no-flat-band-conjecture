import PeriodicAcoustic.Class36ZeroAxialSchur
import PeriodicAcoustic.Class38DegreeTwoBudget

/-! The last zero-sector Schur step when a physical inverse bound has
already been proved on the two interacting exterior halves. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class36 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- An outer forced estimate at one linked phase and the unscaled
zero-sector gap omit that energy for the full stationary tensor. -/
theorem stationaryField_not_flat_of_zeroSector_outer_residual
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a A A₁ : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A)
    (hA₁ : 0 ≤ A₁) (hDer : ∀ x, ‖scalarMomentum 0 (fun y => (α y : ℂ)) x‖ ≤ A₁)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (b c : Fin 2 → ℝ) (E : ℝ) {g τ κ : ℝ} (hτ : 0 ≤ τ) (hκ : 0 < κ)
    (hsize : A*τ^2+(zeroAxialSchurBudget A A₁ τ)^2/κ < g)
    (hcenter : CentralReferenceWeakGap G hG 0 b c E g)
    (houter : let hα : Continuous α := Complex.continuous_re.comp hs.continuous
      let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
      let T := complexFormPencil (stationaryField α G c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
      ∀ y, axialBandGraphProjection 0 y = 0 → ∀ f : CellL2,
        (∀ p, axialBandGraphProjection 0 p = 0 →
          inner ℂ p (T y) = inner ℂ (formGraphValue 0 p) f) → κ*‖formGraphValue 0 y‖ ≤ ‖f‖) :
    ¬ Flat (stationaryField α G c) E := by
  let hα : Continuous α := Complex.continuous_re.comp hs.continuous
  let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  let hB := transverseReferenceBounded G hG c
  let s : ℂ := (τ : ℂ)*Complex.I
  have hpos (x : Cell) : 0 < α x := ha.trans_le (hfloor x)
  have hApos : 0 < A := (hpos 0).trans_le (hcap 0)
  have habs (x : Cell) : |α x| ≤ A := by simpa only [abs_of_pos (hpos x)] using hcap x
  have hm : ‖axialProfileMultiplier α hα‖ ≤ A := axialProfileMultiplier_opNorm_le_cap α hα hApos.le habs
  have hn : ‖s‖ = τ := by
    dsimp only [s]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ]
  have hK : ‖s^2 • axialProfileMultiplier α hα‖ ≤ A*τ^2 := by
    rw [norm_smul,norm_pow,hn,mul_comm]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hD : ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ)))
      (smooth_scalarMomentum hs 0)‖ ≤ A₁ :=
    smoothL2Mul_opNorm_le_of_pointwise _ _ hA₁ hDer
  have hbudget : smoothAxialCouplingBudget 0 s α hα hs ≤ zeroAxialSchurBudget A A₁ τ := by
    unfold smoothAxialCouplingBudget zeroAxialSchurBudget
    simp only [Nat.cast_zero,mul_zero,zero_add,hn]
    exact add_le_add (mul_le_mul_of_nonneg_right hm (sq_nonneg τ))
      (mul_le_mul_of_nonneg_right hD hτ)
  have hL := (smoothAxialCoupling_opNorm_le 0 s α hα hs).trans hbudget
  have hR := (smoothAxialCoupling_conj_adjoint_opNorm_le 0 s α hα hs).trans hbudget
  have hLR : ‖(smoothAxialCoupling 0 (conj s) α hα hs).adjoint‖*‖smoothAxialCoupling 0 s α hα hs‖ ≤
      (zeroAxialSchurBudget A A₁ τ)^2 := by
    rw [pow_two]
    exact mul_le_mul hR hL (norm_nonneg _) (zeroAxialSchurBudget_nonneg hApos.le hA₁ hτ)
  have hsmall :=
    (add_le_add hK (div_le_div_of_nonneg_right hLR hκ.le)).trans_lt hsize
  have hposField : positiveField (stationaryField α G c) := stationaryField_positive α G c hpos hGpos
  obtain ⟨d,hd,hdEll⟩ := (positiveField_iff_uniform (stationaryField_continuous α G c hα hG)).mp hposField
  exact stationaryField_not_flat_of_zeroAxialSchur_residual α hα hs G hGsym b c hA hB d hd hdEll E s
    hκ hsmall hcenter houter

/-- The degree-two Schur step uses the explicit axial momentum cap. -/
theorem stationaryField_not_flat_of_degreeTwo_outer_residual
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a A : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A)
    (hdegree : AxialProfileDegree 2 α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (b c : Fin 2 → ℝ) (E : ℝ) {g τ κ : ℝ} (hτ : 0 ≤ τ) (hκ : 0 < κ)
    (hsize : A*τ^2+(zeroAxialSchurBudget A (22*Real.pi*A) τ)^2/κ < g)
    (hcenter : CentralReferenceWeakGap G hG 0 b c E g)
    (houter : let hα : Continuous α := Complex.continuous_re.comp hs.continuous
      let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
      let T := complexFormPencil (stationaryField α G c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
      ∀ y, axialBandGraphProjection 0 y = 0 → ∀ f : CellL2,
        (∀ p, axialBandGraphProjection 0 p = 0 →
          inner ℂ p (T y) = inner ℂ (formGraphValue 0 p) f) → κ*‖formGraphValue 0 y‖ ≤ ‖f‖) :
    ¬ Flat (stationaryField α G c) E := by
  have hApos : 0 < A := (ha.trans_le (hfloor 0)).trans_le (hcap 0)
  have habs (x : Cell) : |α x| ≤ A := by simpa only [abs_of_pos (ha.trans_le (hfloor x))] using hcap x
  exact stationaryField_not_flat_of_zeroSector_outer_residual α hs ha hfloor hcap (by positivity)
    (axialScalarMomentum_norm_le_of_degree_two α hs hApos.le habs hdegree)
    G hG hGsym hGpos b c E hτ hκ hsize hcenter houter

end PeriodicAcoustic.Class38
