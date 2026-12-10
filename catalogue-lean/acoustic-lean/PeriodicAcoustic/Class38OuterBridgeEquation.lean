import PeriodicAcoustic.Class38OuterReference
import PeriodicAcoustic.Class38DegreeTwoBridge

/-! The degree-two outer weak equation is equivalent to an identity on the
physical values of the diagonal reference solutions. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class43 Class37

attribute [local instance] circleHaarMeasureSpace

theorem axialL2Projection_eq_zero_of_off_support {S : Set ℤ} {f : CellL2}
    (hf : AxialL2SupportedOn S f) {r : ℤ} (hr : r ∉ S) : axialL2Projection r f = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,axialL2Projection_coeff,
    ← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases h : n 0 = r
  · rw [ite_eq_left h,hf n (h.symm ▸ hr)]
  · rw [ite_eq_right h]

theorem bridge_same_half_pairing (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    {S : Set ℤ} {v u : CellL2}
    (hv : AxialL2SupportedOn S v) (hu : AxialL2SupportedOn S u)
    (hS : (1:ℤ) ∉ S ∨ (-1:ℤ) ∉ S) :
    inner ℂ v (degreeTwoAxialBridge α hα τ u) = 0 := by
  rw [degreeTwoAxialBridge,smul_apply,add_apply,inner_smul_right,inner_add_right]
  simp only [ContinuousLinearMap.comp_apply,← axialL2Projection_inner]
  rcases hS with h | h <;>
    simp only [axialL2Projection_eq_zero_of_off_support hv h,
      axialL2Projection_eq_zero_of_off_support hu h,map_zero,inner_zero_left,inner_zero_right,
      add_zero,mul_zero]

theorem degreeTwoOuterDiagonalPairing_add_bridge
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E τ : ℝ) (hdeg : AxialProfileDegree 2 α)
    (v u : formGraph 0) (hv : axialBandGraphProjection 0 v = 0)
    (hu : axialBandGraphProjection 0 u = 0) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    outerDiagonalPairing T v u +
      inner ℂ (formGraphValue 0 v) (degreeTwoAxialBridge α hα τ (formGraphValue 0 u)) =
      inner ℂ v (T u) := by
  dsimp only
  set T := complexFormPencil (stationaryField α G c) hA E
    (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
  let K := degreeTwoAxialBridge α hα τ
  let V := formGraphValue 0
  have hvp := positiveAxialPart_outerSupport hv
  have hvm := negativeAxialPart_outerSupport hv
  have hup := positiveAxialPart_outerSupport hu
  have hum := negativeAxialPart_outerSupport hu
  have hpm := (degreeTwoAxialBridge_opposite_pairings α hα G hG b c hA hB E τ hdeg hvp hum).1
  have hmp := (degreeTwoAxialBridge_opposite_pairings α hα G hG b c hA hB E τ hdeg hup hvm).2
  have hpp := bridge_same_half_pairing α hα τ hvp hup (Or.inr (by norm_num))
  have hmm := bridge_same_half_pairing α hα τ hvm hum (Or.inl (by norm_num))
  change outerDiagonalPairing T v u + inner ℂ (V v) (K (V u)) = inner ℂ v (T u)
  have hsplit :
      inner ℂ v (T u) =
        inner ℂ (positiveAxialPart v) (T (positiveAxialPart u)) +
        inner ℂ (positiveAxialPart v) (T (negativeAxialPart u)) +
        (inner ℂ (negativeAxialPart v) (T (positiveAxialPart u)) +
         inner ℂ (negativeAxialPart v) (T (negativeAxialPart u))) := by
    conv_lhs =>
      rw [← positive_negative_axialParts_sum hv,← positive_negative_axialParts_sum hu]
    simp only [map_add,inner_add_left,inner_add_right]
    abel
  have hbridge : inner ℂ (V v) (K (V u)) =
      inner ℂ (V (positiveAxialPart v)) (K (V (negativeAxialPart u))) +
      inner ℂ (V (negativeAxialPart v)) (K (V (positiveAxialPart u))) := by
    conv_lhs =>
      rw [← positive_negative_axialParts_sum hv,← positive_negative_axialParts_sum hu]
    simp only [map_add,inner_add_left,inner_add_right,show V = formGraphValue 0 from rfl,
      show K = degreeTwoAxialBridge α hα τ from rfl,hpp,hmm,zero_add,add_zero]
    exact add_comm _ _
  rw [hsplit,hbridge,← hpm,← hmp,outerDiagonalPairing]
  abel

theorem outerReferenceValue_add_bridge_eq
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E τ : ℝ) (hdeg : AxialProfileDegree 2 α)
    (Splus : CellL2 →L[ℂ] axialHalfGraph 1) (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1))
    {γ : ℝ} (hγ : 0 < γ) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    IsAxialHalfWeakInverse 1 T Splus → IsAxialHalfWeakInverse (-1) T Sminus →
    (∀ v : axialHalfGraph 1, γ*‖axialHalfValue 1 v‖^2 ≤ (inner ℂ v.1 (T v.1)).im) →
    (∀ v : axialHalfGraph (-1), γ*‖axialHalfValue (-1) v‖^2 ≤ -(inner ℂ v.1 (T v.1)).im) →
    ∀ (f : CellL2) (u : formGraph 0), axialBandGraphProjection 0 u = 0 →
    (∀ v : formGraph 0, axialBandGraphProjection 0 v = 0 →
      inner ℂ v (T u) = inner ℂ (formGraphValue 0 v) f) →
    formGraphValue 0 u +
      outerReferenceValue Splus Sminus (degreeTwoAxialBridge α hα τ (formGraphValue 0 u)) =
      outerReferenceValue Splus Sminus f := by
  dsimp only
  intro hp hm hP hM f u hu hweak
  set T := complexFormPencil (stationaryField α G c) hA E
    (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
  let g := degreeTwoAxialBridge α hα τ (formGraphValue 0 u)
  have hdiag (v : formGraph 0) (hv : axialBandGraphProjection 0 v = 0) :
      outerDiagonalPairing T v u = inner ℂ (formGraphValue 0 v) (f-g) := by
    rw [inner_sub_right,← hweak v hv]
    apply eq_sub_of_add_eq
    exact degreeTwoOuterDiagonalPairing_add_bridge α hα G hG b c hA hB E τ hdeg v u hv hu
  have heq := outerReferenceGraph_eq_of_weak T Splus Sminus hp hm hγ (s := 1)
    (by simpa only [one_mul] using hP) (by simpa only [neg_mul,one_mul] using hM) (f-g) u hu hdiag
  have hval := congrArg (formGraphValue 0) heq
  change formGraphValue 0 u = outerReferenceValue Splus Sminus (f-g) at hval
  rw [map_sub] at hval
  exact eq_sub_iff_add_eq.mp hval

end PeriodicAcoustic.Class38
