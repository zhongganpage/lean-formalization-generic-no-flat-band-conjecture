import PeriodicAcoustic.Class38FiniteReferenceBridge
import PeriodicAcoustic.Class38FinitePhysicalReference
import PeriodicAcoustic.Class38FiniteTraceTails

/-! The physical finite-degree reference and the bounded bridge yield
the exact forced equation on the nonzero axial complement. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

theorem exists_stationaryFiniteReference_bridge_residual
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M < 2*(N+1))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let s : ℂ := (τ : ℂ)*Complex.I
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    let U := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) (((-τ : ℝ) : ℂ)*Complex.I))
    let V := formGraphValue 0
    let rows := finiteReferenceTraceRows (N+M)
    let K := finiteAxialBridge α hα s (finiteReferenceEdges N M)
    let ρ := (τ*(2*Real.pi*a))⁻¹
    ∃ R R' : CellL2 →L[ℂ] CellL2,
      ‖R‖ ≤ ρ ∧ R.adjoint = R' ∧ HasFiniteAxialReferenceRows rows T R ρ ∧
      HasFiniteAxialReferenceRows rows U R' ρ ∧
      ∀ (f : CellL2) (u : formGraph 0), axialBandGraphProjection 0 u = 0 →
        (∀ v, axialBandGraphProjection 0 v = 0 → inner ℂ v (T u) = inner ℂ (V v) f) →
        V u+R (K (V u)) = R f := by
  dsimp only
  obtain ⟨Y,Y',hY,_,hNorm,hAdj,hRows,hRows'⟩ :=
    exists_stationaryFiniteReferenceInverse_of_cutoff α hα ha hfloor hdegree hMN
      G hG hGsym hGpos b c hA hB E hτ
  refine ⟨_,_,hNorm,hAdj,fun f r hr => hRows f r (mem_finiteReferenceTraceRows.mp hr).1,
    fun f r hr => hRows' f r (mem_finiteReferenceTraceRows.mp hr).1,?_⟩
  intro f u hu hweak
  let K := finiteAxialBridge α hα ((τ : ℂ)*Complex.I) (finiteReferenceEdges N M)
  let V := formGraphValue 0
  let f' := f-K (V u)
  have he := hY.unique f' u ((axialProjection_zero_eq_axialBandGraphProjection_zero u).trans hu) ?_
  · have hValue := congrArg V he
    change V u = (V.comp Y) (f-K (V u)) at hValue
    rw [map_sub] at hValue
    exact eq_sub_iff_add_eq.mp hValue
  · intro v hv
    have hv' : axialBandGraphProjection 0 v = 0 :=
      (axialProjection_zero_eq_axialBandGraphProjection_zero v).symm.trans hv
    rw [show f' = f-K (V u) from rfl,inner_sub_right,← hweak v hv']
    apply eq_sub_of_add_eq
    exact stationaryField_finiteReferenceDiagonalPairing_add_bridge α hα G hGsym b c hA hB E
      ((τ : ℂ)*Complex.I) hdegree N v u hv' hu

end PeriodicAcoustic.Class38
