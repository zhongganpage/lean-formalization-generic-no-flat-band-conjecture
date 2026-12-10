import PeriodicAcoustic.Class63AxialTailCompression
import PeriodicAcoustic.Class63SignedGarding
import PeriodicAcoustic.Class63LiteralDiskReduction
import PeriodicAcoustic.Class38PhysicalHalfInverse
import PeriodicAcoustic.Class56NormalizedNegativeReserve

/-! The actual exterior axial inverse and its exact radius-1/2 disk. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class37 Class38 Class40 Class56

attribute [local instance] circleHaarMeasureSpace

private theorem sourceSign_on_row (r : ℤ) (u : formGraph 0) :
    sourceReferenceSign (axialProjection r u) = if r < 0 then -axialProjection r u else axialProjection r u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [sourceReferenceSign_coeff,axialProjection_value_coeff]
  by_cases hr : r < 0
  · simp only [ite_eq_left hr,map_neg,← coefficientCLM_apply n]
    simp only [coefficientCLM_apply,axialProjection_value_coeff]
    by_cases hn : n 0 = r <;> simp [hn,hr]
  · rw [ite_eq_right hr,axialProjection_value_coeff]
    by_cases hn : n 0 = r <;> simp [hn,hr]

private theorem axialRows_cross_inner_zero {r m : ℤ} (h : r ≠ m) (u v : formGraph 0) :
    inner ℂ (axialProjection r u) (axialProjection m v) = 0 := by
  have hz : axialProjection r (axialProjection m v) = 0 := by
    apply finiteReferenceGraph_eq_of_coeff
    intro n
    have hz : mFourierCoeff (0 : CellL2) n = 0 := by rw [← coefficientCLM_apply n,map_zero]
    rw [axialProjection_value_coeff,axialProjection_value_coeff,map_zero,hz]
    by_cases hn : n 0 = r <;> simp [hn,h]
  rw [axialProjection_inner, hz,inner_zero_right]

theorem sourceReferenceSign_selfAdjoint : IsSelfAdjoint sourceReferenceSign := by
  show sourceReferenceSign.adjoint = sourceReferenceSign
  apply graphOperator_eq_of_axialRowPairings
  intro r m v u
  rw [ContinuousLinearMap.adjoint_inner_right,sourceSign_on_row,sourceSign_on_row]
  by_cases h : r = m
  · subst m
    by_cases hr : r < 0 <;> simp [hr,inner_neg_left,inner_neg_right]
  · by_cases hr : r < 0 <;> by_cases hm : m < 0 <;> simp [hr,hm,inner_neg_left,inner_neg_right,
      axialRows_cross_inner_zero h]

private theorem exteriorHalf_sum (u : formGraph 0) :
    axialExteriorHalfProjection false u+axialExteriorHalfProjection true u = exteriorGraphProjection u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [map_add,← coefficientCLM_apply n,map_add]
  simp only [coefficientCLM_apply,axialExteriorHalfProjection_coeff,exteriorGraphProjection_coeff]
  change ((if n 0 ≤ -3 then _ else 0)+(if 2 ≤ n 0 then _ else 0)) = _
  simp only [mem_coreAxialRows]
  split_ifs <;> first | omega | simp_all

private theorem exteriorReference_strict_signed (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0) :
    (3/400:ℝ)*‖formGraphValue 0 (exteriorGraphProjection u)‖^2 ≤
      (inner ℂ (sourceReferenceSign u) (exteriorGraphReference (normalizedPencil e β) u)).im := by
  let n := axialExteriorHalfProjection false u
  let p := axialExteriorHalfProjection true u
  have hn : AxialL2SupportedOn (Set.Iic (-2:ℤ)) (formGraphValue 0 n) := by
    intro k hk
    apply axialExteriorHalfProjection_support false u
    change ¬ k 0 ≤ (-3:ℤ)
    change ¬ k 0 ≤ (-2:ℤ) at hk
    omega
  have hp : AxialL2SupportedOn (Set.Ioi (0:ℤ)) (formGraphValue 0 p) := by
    intro k hk
    apply axialExteriorHalfProjection_support true u
    change ¬ (2:ℤ) ≤ k 0
    change ¬ 0 < k 0 at hk
    omega
  have hn' := normalizedPencil_negativeOuter_firstFour_after_debit e β n hn
  dsimp only at hn'
  have hn'' : (3/200:ℝ)*‖formGraphValue 0 n‖^2 ≤ -(inner ℂ n (normalizedPencil e β n)).im := by
    linarith only [hn',sq_nonneg ‖axialL2Projection (-2) (formGraphValue 0 n)‖,
      sq_nonneg ‖axialL2Projection (-3) (formGraphValue 0 n)‖,
      sq_nonneg ‖axialL2Projection (-4) (formGraphValue 0 n)‖,
      sq_nonneg ‖axialL2Projection (-5) (formGraphValue 0 n)‖]
  have hp' := normalizedPencil_positiveOuter_strict e β p hp
  have hNorm : ‖formGraphValue 0 (exteriorGraphProjection u)‖ ≤ ‖formGraphValue 0 n‖+‖formGraphValue 0 p‖ := by
    rw [← exteriorHalf_sum,map_add]
    exact norm_add_le _ _
  have hN := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [exteriorGraphReference_signed_im]
  change _ ≤ -(inner ℂ n (normalizedPencil e β n)).im+(inner ℂ p (normalizedPencil e β p)).im
  nlinarith only [hn'',hp',hN,sq_nonneg (‖formGraphValue 0 n‖-‖formGraphValue 0 p‖),sq_nonneg ‖formGraphValue 0 p‖]

private theorem coreAdjoint : coreGraphProjection.adjoint = coreGraphProjection := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (coreGraphProjection u) v = inner ℂ u (coreGraphProjection v)
  simp only [coreGraphProjection,sum_apply,sum_inner,inner_sum,axialProjection_inner]

private theorem coreIdem (u : formGraph 0) : coreGraphProjection (coreGraphProjection u) = coreGraphProjection u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp only [coreGraphProjection_coeff]
  split_ifs <;> rfl

private theorem exteriorReference_re_eq (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0) :
    let q := exteriorGraphProjection u
    (inner ℂ u (exteriorGraphReference (normalizedPencil e β) u)).re =
      (inner ℂ q (normalizedPencil e β q)).re+‖coreGraphProjection u‖^2 := by
  have hQ := ContinuousLinearMap.adjoint_inner_right exteriorGraphProjection u
    (normalizedPencil e β (exteriorGraphProjection u))
  have hP := ContinuousLinearMap.adjoint_inner_right coreGraphProjection u (coreGraphProjection u)
  rw [exteriorProjection_adjoint] at hQ
  rw [coreAdjoint,coreIdem] at hP
  have hNorm : (inner ℂ (coreGraphProjection u) (coreGraphProjection u)).re = ‖coreGraphProjection u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (coreGraphProjection u)).symm
  simp only [exteriorGraphReference,exteriorGraphBlock,add_apply,ContinuousLinearMap.comp_apply,
    inner_add_right,Complex.add_re,hQ,hP,hNorm]

private theorem exteriorReference_garding (e : ℝ) (β : Fin 2 → ℝ) :
    ∃ c > 0, ∃ D ≥ 0, ∀ u : formGraph 0,
      c*‖u‖^2 ≤ (inner ℂ u (exteriorGraphReference (normalizedPencil e β) u)).re+
        D*‖formGraphValue 0 (exteriorGraphProjection u)‖^2 := by
  obtain ⟨c,hc,D,hD,hG⟩ := physicalGarding Class49.tensor.field Class49.tensor.boundedField
    Class49.tensor.field_continuous Class49.tensor.field_symmetric (by norm_num : (0:ℝ) < 1/50)
    Class49.elliptic (physicalScale*e) (comparisonPhase β)
  let c₀ : ℝ := min (c/physicalScale) 1
  have hc₀ : 0 < c₀ := lt_min (div_pos hc physicalScale_pos) (by norm_num)
  refine ⟨c₀/2,by positivity,D/physicalScale,div_nonneg hD physicalScale_pos.le,?_⟩
  intro u
  let q := exteriorGraphProjection u
  let p := coreGraphProjection u
  have hBase : (c/physicalScale)*‖q‖^2 ≤ (inner ℂ q (normalizedPencil e β q)).re+
      (D/physicalScale)*‖formGraphValue 0 q‖^2 := by
    have h := mul_le_mul_of_nonneg_left (hG q) (inv_nonneg.mpr physicalScale_pos.le)
    let U := complexFormPencil Class49.tensor.field Class49.tensor.boundedField (physicalScale*e) (comparisonPhase β)
    have hPair : inner ℂ q (((physicalScale:ℂ)⁻¹) • (U q)) =
        ((physicalScale:ℂ)⁻¹)*inner ℂ q (U q) := inner_smul_right q (U q) _
    change (c/physicalScale)*‖q‖^2 ≤ (inner ℂ q (((physicalScale:ℂ)⁻¹) • U q)).re+
      (D/physicalScale)*‖formGraphValue 0 q‖^2
    rw [hPair,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,div_eq_mul_inv,div_eq_mul_inv]
    change physicalScale⁻¹*(c*‖q‖^2) ≤ physicalScale⁻¹*((inner ℂ q (U q)).re+D*‖formGraphValue 0 q‖^2) at h
    nlinarith only [h]
  have hSum : u = p+q := by
    change u = coreGraphProjection u+(u-coreGraphProjection u)
    abel
  have hN : ‖u‖ ≤ ‖p‖+‖q‖ := by nth_rw 1 [hSum]; exact norm_add_le _ _
  have hSq : ‖u‖^2 ≤ 2*(‖p‖^2+‖q‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hN 2,sq_nonneg (‖p‖-‖q‖)]
  have hQ := mul_le_mul_of_nonneg_right (min_le_left (c/physicalScale) 1) (sq_nonneg ‖q‖)
  have hP := mul_le_mul_of_nonneg_right (min_le_right (c/physicalScale) 1) (sq_nonneg ‖p‖)
  have hSq' := mul_le_mul_of_nonneg_left hSq (show 0 ≤ c₀/2 by positivity)
  rw [exteriorReference_re_eq]
  change _ ≤ (inner ℂ q (normalizedPencil e β q)).re+‖p‖^2+(D/physicalScale)*‖formGraphValue 0 q‖^2
  change c₀*‖q‖^2 ≤ _ at hQ
  change c₀*‖p‖^2 ≤ _ at hP
  linarith only [hBase,hQ,hP,hSq']

theorem exteriorGraphReference_bijective (e : ℝ) (β : Fin 2 → ℝ) :
    Function.Bijective (exteriorGraphReference (normalizedPencil e β)) := by
  obtain ⟨c,hc,D,hD,hG⟩ := exteriorReference_garding e β
  exact bijective_of_signedGarding _ sourceReferenceSign sourceReferenceSign_selfAdjoint
    (fun u => ‖formGraphValue 0 (exteriorGraphProjection u)‖^2) hc hD
    (by norm_num : (0:ℝ)<3/400) hG (exteriorReference_strict_signed e β)

/-- The actual signed exterior has a continuous inverse for every
energy and real transverse phase. -/
def axialTailEquiv (e : ℝ) (β : Fin 2 → ℝ) : formGraph 0 ≃L[ℂ] formGraph 0 :=
  ContinuousLinearEquiv.ofBijective (exteriorGraphReference (normalizedPencil e β))
    (LinearMap.ker_eq_bot.mpr (exteriorGraphReference_bijective e β).injective)
    (LinearMap.range_eq_top.mpr (exteriorGraphReference_bijective e β).surjective)

theorem axialTailEquiv_toContinuousLinearMap (e : ℝ) (β : Fin 2 → ℝ) :
    (axialTailEquiv e β).toContinuousLinearMap = exteriorGraphReference (normalizedPencil e β) := rfl

theorem literalAxialTailDisk (e : ℝ) (β : Fin 2 → ℝ) :
    ‖tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign‖ ≤ (1/2 : ℝ) :=
  compressedTailInverse_disk (axialTailEquiv e β) graphTailTrace sourceReferenceSign tailBoundarySign
    tailBoundarySign_isSelfAdjoint tailBoundarySign_norm graphTailTrace_intertwines_sign
    (exteriorGraphReference_trace e β)

theorem noFlatOn_middle_of_literal_centered_gain
    (M : Fin 7 → ℝ → formGraph 0 ≃L[ℂ] formGraph 0)
    (hM : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      (M i e).toContinuousLinearMap = literalCenteredCoreReference e (windowRow i).transversePhase)
    (hGain : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      ‖normalizedRightBoundary.comp ((M i e).symm.toContinuousLinearMap.comp normalizedLeftBoundary)‖ < (2 : ℝ)) :
    NoFlatOn Class49.tensor.field (Set.Icc (physicalScale*(718/100)) (physicalScale*(1238/100))) :=
  noFlatOn_middle_of_literalTrace_and_gain (fun i e => axialTailEquiv e (windowRow i).transversePhase) M
    (fun i e _ => axialTailEquiv_toContinuousLinearMap e (windowRow i).transversePhase) hM
    (fun i e _ => exteriorGraphReference_trace e (windowRow i).transversePhase) hGain

end PeriodicAcoustic.Class63
