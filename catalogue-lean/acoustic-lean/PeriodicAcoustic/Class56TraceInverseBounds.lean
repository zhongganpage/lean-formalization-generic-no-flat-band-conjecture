import PeriodicAcoustic.Class56SignedReference
import PeriodicAcoustic.Class56InverseRowBounds
import PeriodicAcoustic.Class38FiniteTraceProjection

/-! The literal retained inverse and its adjoint satisfy the exact
six- and ten-row norm bounds with the physical orthogonal traces. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class38 Class43

attribute [local instance] circleHaarMeasureSpace

def tenReferenceRows : Finset ℤ := Finset.Icc (-5) 4

theorem norm_sq_finiteAxialTrace (J : Finset ℤ) (f : CellL2) :
    ‖finiteAxialTrace J f‖^2 = ∑ r ∈ J, ‖axialL2Projection r f‖^2 := by
  have h := (axialL2Projection_norm_hasSum (finiteAxialTrace J f)).tsum_eq
  rw [← h,tsum_eq_sum]
  · apply Finset.sum_congr rfl
    intro r hr
    rw [axialL2Projection_finiteAxialTrace,ite_eq_left hr]
  · intro r hr
    rw [axialL2Projection_finiteAxialTrace,ite_eq_right hr,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem sixReferenceTrace_mass (u : formGraph 0) :
    ‖finiteAxialTrace crossingReferenceRows (formGraphValue 0 u)‖^2 =
      referenceRowMass (-3) u+referenceRowMass (-2) u+referenceRowMass (-1) u+
        referenceRowMass 0 u+referenceRowMass 1 u+referenceRowMass 2 u := by
  have hJ : crossingReferenceRows = ({-3,-2,-1,0,1,2}:Finset ℤ) := by
    ext r
    simp only [crossingReferenceRows,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  rw [norm_sq_finiteAxialTrace,hJ]
  norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,referenceRowMass]
  ring

theorem tenReferenceTrace_mass (u : formGraph 0) :
    ‖finiteAxialTrace tenReferenceRows (formGraphValue 0 u)‖^2 =
      referenceRowMass (-5) u+referenceRowMass (-4) u+referenceRowMass (-3) u+
        referenceRowMass (-2) u+referenceRowMass (-1) u+referenceRowMass 0 u+
        referenceRowMass 1 u+referenceRowMass 2 u+referenceRowMass 3 u+referenceRowMass 4 u := by
  have hJ : tenReferenceRows = ({-5,-4,-3,-2,-1,0,1,2,3,4}:Finset ℤ) := by
    ext r
    simp only [tenReferenceRows,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  rw [norm_sq_finiteAxialTrace,hJ]
  norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,referenceRowMass]
  ring

theorem sourceReferenceSign_trace_norm (J : Finset ℤ) (u : formGraph 0) :
    ‖finiteAxialTrace J (formGraphValue 0 (sourceReferenceSign u))‖ =
      ‖finiteAxialTrace J (formGraphValue 0 u)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_finiteAxialTrace,sourceReferenceSign_projection_norm]

def actualRetainedEquiv (e : ℝ) (β : TransversePhase) : formGraph 0 ≃L[ℂ] formGraph 0 :=
  retainedPencilEquiv e β actualCrossing (retainedPencil_actualCrossing_injective e β)

theorem actualRetainedEquiv_toContinuousLinearMap (e : ℝ) (β : TransversePhase) :
    (actualRetainedEquiv e β).toContinuousLinearMap = retainedPencil e β actualCrossing :=
  retainedPencilEquiv_toContinuousLinearMap _ _ _ _

def actualReferenceValueInverse (e : ℝ) (β : TransversePhase) : CellL2 →L[ℂ] CellL2 :=
  valueSpaceReferenceInverse (actualRetainedEquiv e β) (formGraphValue 0)

theorem actualReferenceInverse_row_norms (e : ℝ) (β : TransversePhase) :
    let P := finiteAxialTrace crossingReferenceRows
    let P1 := finiteAxialTrace tenReferenceRows
    let R := actualReferenceValueInverse e β
    ‖P.comp (R.comp P)‖ ≤ 5 ∧ ‖P1.comp (R.comp P)‖ ≤ 10 := by
  dsimp only
  have h := referenceInverse_row_norms (actualRetainedEquiv e β) sourceReferenceSign
    (finiteAxialTrace crossingReferenceRows) (finiteAxialTrace tenReferenceRows)
    (fun u => (sourceReferenceSign_trace_norm _ u).le) (fun u => by
      rw [sixReferenceTrace_mass]
      change _ ≤ (inner ℂ (sourceReferenceSign u) ((actualRetainedEquiv e β).toContinuousLinearMap u)).im
      rw [actualRetainedEquiv_toContinuousLinearMap]
      exact retainedPencil_signed_sixRows e β u)
    (fun u => by
      rw [tenReferenceTrace_mass]
      change _ ≤ (inner ℂ (sourceReferenceSign u) ((actualRetainedEquiv e β).toContinuousLinearMap u)).im
      rw [actualRetainedEquiv_toContinuousLinearMap]
      exact retainedPencil_signed_tenRows e β u)
  dsimp only at h
  rw [finiteAxialTrace_adjoint] at h
  exact h

private theorem adjoint_comp_symm_adjoint_eq_one (D : formGraph 0 ≃L[ℂ] formGraph 0) :
    D.toContinuousLinearMap.adjoint.comp D.symm.toContinuousLinearMap.adjoint = 1 := by
  have h : D.symm.toContinuousLinearMap.comp D.toContinuousLinearMap = 1 := by
    ext u : 1
    exact D.symm_apply_apply u
  rw [← ContinuousLinearMap.adjoint_comp,h,ContinuousLinearMap.adjoint_one]

private def graphAdjointEquiv (D : formGraph 0 ≃L[ℂ] formGraph 0) :
    formGraph 0 ≃L[ℂ] formGraph 0 where
  toLinearEquiv :=
    { toLinearMap := D.toContinuousLinearMap.adjoint.toLinearMap
      invFun := D.symm.toContinuousLinearMap.adjoint
      left_inv := fun u => congrArg (fun L : formGraph 0 →L[ℂ] formGraph 0 => L u)
        (adjoint_comp_symm_adjoint_eq_one D.symm)
      right_inv := fun u => congrArg (fun L : formGraph 0 →L[ℂ] formGraph 0 => L u)
        (adjoint_comp_symm_adjoint_eq_one D) }
  continuous_toFun := D.toContinuousLinearMap.adjoint.continuous
  continuous_invFun := D.symm.toContinuousLinearMap.adjoint.continuous

private theorem graphAdjointEquiv_valueSpaceInverse (D : formGraph 0 ≃L[ℂ] formGraph 0) :
    (valueSpaceReferenceInverse D (formGraphValue 0)).adjoint =
      valueSpaceReferenceInverse (graphAdjointEquiv D) (formGraphValue 0) := by
  simp only [valueSpaceReferenceInverse,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_assoc]
  rfl

theorem actualReferenceInverse_adjoint_row_norms (e : ℝ) (β : TransversePhase) :
    let P := finiteAxialTrace crossingReferenceRows
    let P1 := finiteAxialTrace tenReferenceRows
    let R := (actualReferenceValueInverse e β).adjoint
    ‖P.comp (R.comp P)‖ ≤ 5 ∧ ‖P1.comp (R.comp P)‖ ≤ 10 := by
  dsimp only
  let D := actualRetainedEquiv e β
  let Da := graphAdjointEquiv D
  have hDa : Da.toContinuousLinearMap = (retainedPencil e β actualCrossing).adjoint :=
    congrArg ContinuousLinearMap.adjoint (actualRetainedEquiv_toContinuousLinearMap e β)
  have h := referenceInverse_row_norms Da (-sourceReferenceSign)
    (finiteAxialTrace crossingReferenceRows) (finiteAxialTrace tenReferenceRows)
    (fun u => by
      simp only [neg_apply,map_neg,norm_neg]
      exact (sourceReferenceSign_trace_norm _ u).le)
    (fun u => by
      rw [sixReferenceTrace_mass]
      change _ ≤ (inner ℂ (-sourceReferenceSign u) (Da.toContinuousLinearMap u)).im
      rw [hDa]
      exact retainedPencil_adjoint_signed_sixRows e β u)
    (fun u => by
      rw [tenReferenceTrace_mass]
      change _ ≤ (inner ℂ (-sourceReferenceSign u) (Da.toContinuousLinearMap u)).im
      rw [hDa]
      exact retainedPencil_adjoint_signed_tenRows e β u)
  dsimp only at h
  rw [finiteAxialTrace_adjoint] at h
  change _ ≤ 5 ∧ _ ≤ 10
  unfold actualReferenceValueInverse
  rw [graphAdjointEquiv_valueSpaceInverse]
  exact h

end PeriodicAcoustic.Class56
