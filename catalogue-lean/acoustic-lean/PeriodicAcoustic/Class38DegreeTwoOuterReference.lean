import PeriodicAcoustic.Class38OuterBridgeEquation
import PeriodicAcoustic.Class38ConjugateOuterReference
import PeriodicAcoustic.Class38SameSign

/-! The physical degree-two reference, its conjugate-height row witnesses and
the bounded bridge identity for the full outer weak equation. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class43 Class37

attribute [local instance] circleHaarMeasureSpace

def HasOuterReferenceRows (T : formGraph 0 →L[ℂ] formGraph 0)
    (R : CellL2 →L[ℂ] CellL2) (ρ : ℝ) : Prop :=
  ∀ (f : CellL2) (r : ℤ), r = -1 ∨ r = 1 →
    ∃ u : formGraph 0,
      ‖formGraphValue 0 u‖ ≤ ρ*‖f‖ ∧
      axialL2Projection r (formGraphValue 0 u) = axialL2Projection r (R f) ∧
      ∀ v : formGraph 0, axialProjection r v = v →
        inner ℂ v (T u) = inner ℂ (formGraphValue 0 v) f

private theorem axialHalfGraph_mem_of_row {r : ℤ} (hr : r = -1 ∨ r = 1)
    {v : formGraph 0} (hv : axialProjection r v = v) : v ∈ axialHalfGraph r := by
  apply (axialHalfGraph_mem_iff r v).mpr
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,axialSectorGraphProjection_value_coeff]
  by_cases hn : n 0 = r
  · have hh : axialSectorLabel n = r := by
      rcases hr with h | h <;> simp [hn,h]
    rw [ite_eq_left hh]
  · rw [show mFourierCoeff (formGraphValue 0 v) n = 0 by
        rw [← hv,axialProjection_value_coeff,ite_eq_right hn],ite_self]

theorem outerReferenceValue_hasRows (T : formGraph 0 →L[ℂ] formGraph 0)
    (Splus : CellL2 →L[ℂ] axialHalfGraph 1) (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1))
    (hp : IsAxialHalfWeakInverse 1 T Splus) (hm : IsAxialHalfWeakInverse (-1) T Sminus)
    {ρ : ℝ} (hNp : ‖(axialHalfValue 1).comp Splus‖ ≤ ρ)
    (hNm : ‖(axialHalfValue (-1)).comp Sminus‖ ≤ ρ) :
    HasOuterReferenceRows T (outerReferenceValue Splus Sminus) ρ := by
  intro f r hr
  rcases hr with rfl | rfl
  · refine ⟨(Sminus f).1,((axialHalfValue (-1)).comp Sminus).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right hNm (norm_nonneg f)),?_,?_⟩
    · change axialL2Projection (-1) (axialHalfValue (-1) (Sminus f)) =
        axialL2Projection (-1) (outerReferenceValue Splus Sminus f)
      rw [outerReferenceValue_apply,map_add,
        axialL2Projection_eq_zero_of_off_support (axialHalfValue_support_positive _) (by norm_num),zero_add]
    · intro v hv
      exact hm f ⟨v,axialHalfGraph_mem_of_row (Or.inl rfl) hv⟩
  · refine ⟨(Splus f).1,((axialHalfValue 1).comp Splus).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right hNp (norm_nonneg f)),?_,?_⟩
    · change axialL2Projection 1 (axialHalfValue 1 (Splus f)) =
        axialL2Projection 1 (outerReferenceValue Splus Sminus f)
      rw [outerReferenceValue_apply,map_add,
        axialL2Projection_eq_zero_of_off_support (axialHalfValue_support_negative _) (by norm_num),add_zero]
    · intro v hv
      exact hp f ⟨v,axialHalfGraph_mem_of_row (Or.inr rfl) hv⟩

theorem exists_degreeTwoOuterReference
    (α : Cell → ℝ) (hα : Continuous α) {a A : ℝ} (ha : 0 < a)
    (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A) (hdegree : AxialProfileDegree 2 α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    let U := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) (((-τ : ℝ) : ℂ)*Complex.I))
    let ρ := (τ*(Real.pi*a*Real.sqrt (a/A)))⁻¹
    ∃ R R' : CellL2 →L[ℂ] CellL2,
      ‖R‖ ≤ ρ ∧ R.adjoint = R' ∧ HasOuterReferenceRows T R ρ ∧ HasOuterReferenceRows U R' ρ ∧
      ∀ (f : CellL2) (u : formGraph 0), axialBandGraphProjection 0 u = 0 →
        (∀ v : formGraph 0, axialBandGraphProjection 0 v = 0 →
          inner ℂ v (T u) = inner ℂ (formGraphValue 0 v) f) →
        formGraphValue 0 u + R (degreeTwoAxialBridge α hα τ (formGraphValue 0 u)) = R f := by
  dsimp only
  let z := alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)
  let T := complexFormPencil (stationaryField α G c) hA E z
  let γ := τ*(Real.pi*a*Real.sqrt (a/A))
  have hApos : 0 < A := ha.trans_le ((hfloor 0).trans (hcap 0))
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hc := stationaryField_continuous α G c hα hG
  have hs := stationaryField_symmetric α G c hGsym
  obtain ⟨d,hd,hell⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive α G c (fun x => ha.trans_le (hfloor x)) hGpos)
  have hP (v : axialHalfGraph 1) : γ*‖axialHalfValue 1 v‖^2 ≤ (inner ℂ v.1 (T v.1)).im :=
    stationaryField_linkedPencil_im_lower_positive_of_degree_two α hα ha hfloor hcap hdegree
      G hGsym b c hA hB E hτ.le (axialHalfValue_support_positive v)
  have hM (v : axialHalfGraph (-1)) : γ*‖axialHalfValue (-1) v‖^2 ≤ -(inner ℂ v.1 (T v.1)).im :=
    stationaryField_linkedPencil_im_lower_negative_of_degree_two α hα ha hfloor hcap hdegree
      G hGsym b c hA hB E hτ.le (axialHalfValue_support_negative v)
  obtain ⟨Sp,Sm,Rp,Rm,hSp,hSm,hRp,hRm,hSnp,hSnm,hRnp,hRnm,hN,hAdj⟩ :=
    exists_conjugateOuterReference (stationaryField α G c) hA hc hs hd hell E z hγ hP hM
  refine ⟨outerReferenceValue Sp Sm,outerReferenceValue Rp Rm,hN,hAdj,
    outerReferenceValue_hasRows T Sp Sm hSp hSm hSnp hSnm,?_,?_⟩
  · rw [← conj_alignedShift_imaginary]
    exact outerReferenceValue_hasRows _ Rp Rm hRp hRm hRnp hRnm
  · exact outerReferenceValue_add_bridge_eq α hα G hGsym b c hA hB E τ hdegree Sp Sm hγ hSp hSm hP hM

end PeriodicAcoustic.Class38
