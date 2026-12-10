import PeriodicAcoustic.Class63FiniteLiftPartitionBlocks

/-! Once the full boundary is included in the exterior section, its
Gram contribution is exactly the original finite boundary Gram. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class59

private theorem gram_eq_of_isometric_transfer {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (C : Y →L[ℂ] X) (C₀ : Z →L[ℂ] X) (P : Z →L[ℂ] Y)
    (hA : C.adjoint = P.comp C₀.adjoint) (hP : ∀ z, P.adjoint (P z) = z) :
    C.comp C.adjoint = C₀.comp C₀.adjoint := by
  have hc : C = C₀.comp P.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.adjoint_comp]
      using congrArg (fun A : X →L[ℂ] Y => A.adjoint) hA
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply]
  rw [hA,hc]
  simp only [ContinuousLinearMap.comp_apply,hP]

set_option maxRecDepth 1600 in
set_option maxHeartbeats 500000 in
theorem finiteLiftExterior_gram_eq_boundary (i : Fin 7) (S : Finset TransverseIndex)
    (hS : transverseDisk (windowRow i) ∪ boundaryTransverseLabels (transverseDisk (windowRow i)) ⊆ S) :
    let F := transverseDisk (windowRow i)
    let E := finiteExteriorLabels i S
    let B := boundaryTransverseLabels F
    let C := finiteLiftCrossPotential F E
    let C₀ := finiteLiftCrossPotential F B
    C.comp C.adjoint = C₀.comp C₀.adjoint := by
  intro F E B C C₀
  have hB : B ⊆ E := by
    intro m hm
    have hBoundary : m ∈ boundaryTransverseLabels F := hm
    have hOff := (Finset.mem_sdiff.mp hBoundary).2
    exact Finset.mem_sdiff.mpr ⟨hS (Finset.mem_union.mpr (Or.inr hm)),hOff⟩
  let P := finiteRowsTransfer (ι := LiftRow) B E
  refine gram_eq_of_isometric_transfer C C₀ P ?_ ?_
  · have hC₀ : C₀.adjoint = finiteLiftCrossPotential B F := finiteLiftCrossPotential_adjoint F B
    rw [hC₀]
    exact finiteLiftExterior_adjoint_through_boundary i S
  · intro x
    have hP : P.adjoint = finiteRowsTransfer E B := finiteRowsTransfer_adjoint B E
    rw [hP]
    exact finiteRowsTransfer_retract B E hB x

end PeriodicAcoustic.Class63
