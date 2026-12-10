import PeriodicAcoustic.Class63PhysicalAxialSplit

/-! The exact physical weak kernel reduces to the four-row Schur
kernel once the exterior reference is invertible. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class40 Class56

attribute [local instance] circleHaarMeasureSpace

abbrev GraphMap := formGraph 0 →L[ℂ] formGraph 0

private theorem coreGraphProjection_adjoint :
    coreGraphProjection.adjoint = coreGraphProjection := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (coreGraphProjection u) v = inner ℂ u (coreGraphProjection v)
  simp only [coreGraphProjection,sum_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun r _ => axialProjection_inner 0 r u v

private theorem coreGraphProjection_idempotent (u : formGraph 0) :
    coreGraphProjection (coreGraphProjection u) = coreGraphProjection u := by
  have h : coreGraphProjection.comp coreGraphProjection = coreGraphProjection := by
    apply graphOperator_eq_of_axialRowPairings
    intro r m v w
    rw [ContinuousLinearMap.comp_apply,coreGraphProjection_on_row]
    by_cases hm : m ∈ coreAxialRows
    · rw [ite_eq_left hm,coreGraphProjection_on_row,ite_eq_left hm]
    · rw [ite_eq_right hm,map_zero]
  exact congrArg (fun T : GraphMap => T u) h

private theorem core_exterior_apply (u : formGraph 0) :
    coreGraphProjection (exteriorGraphProjection u) = 0 := by
  simp only [exteriorGraphProjection,sub_apply,one_apply_eq_self,map_sub,coreGraphProjection_idempotent,sub_self]

theorem exterior_core_apply (u : formGraph 0) :
    exteriorGraphProjection (coreGraphProjection u) = 0 := by
  simp only [exteriorGraphProjection,sub_apply,one_apply_eq_self,coreGraphProjection_idempotent,sub_self]

private theorem exteriorGraphProjection_idempotent (u : formGraph 0) :
    exteriorGraphProjection (exteriorGraphProjection u) = exteriorGraphProjection u := by
  change exteriorGraphProjection u-coreGraphProjection (exteriorGraphProjection u) = exteriorGraphProjection u
  rw [core_exterior_apply,sub_zero]

def boundaryBankOnGraph (F G : Finset ℤ) : GraphMap :=
  (formGraphValue 0).adjoint.comp ((axialBoundaryBank F G).comp (formGraphValue 0))

abbrev leftBoundaryOnGraph := boundaryBankOnGraph coreAxialRows tailBoundaryAxialRows
abbrev rightBoundaryOnGraph := boundaryBankOnGraph tailBoundaryAxialRows coreAxialRows

private theorem bankGraph_inner_rows (F G : Finset ℤ) (r m : ℤ) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (boundaryBankOnGraph F G (axialProjection m u)) =
      if r ∈ F ∧ m ∈ G then
        inner ℂ (formGraphValue 0 v) (normalizedReferenceHop r m (formGraphValue 0 u)) else 0 := by
  simp only [boundaryBankOnGraph,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,axialProjection_value,axialBoundaryBank_inner_rows]

private theorem coreProjection_comp_boundaryBank (F G : Finset ℤ) :
    coreGraphProjection.comp (boundaryBankOnGraph F G) = boundaryBankOnGraph (coreAxialRows ∩ F) G := by
  apply graphOperator_eq_of_axialRowPairings
  intro r m v u
  rw [ContinuousLinearMap.comp_apply,← coreGraphProjection_adjoint,
    ContinuousLinearMap.adjoint_inner_right,coreGraphProjection_on_row,bankGraph_inner_rows]
  by_cases hr : r ∈ coreAxialRows
  · simpa only [hr,ite_true,Finset.mem_inter,true_and] using bankGraph_inner_rows F G r m v u
  · simp [hr]

private theorem boundaryBank_comp_coreProjection (F G : Finset ℤ) :
    (boundaryBankOnGraph F G).comp coreGraphProjection = boundaryBankOnGraph F (coreAxialRows ∩ G) := by
  apply graphOperator_eq_of_axialRowPairings
  intro r m v u
  rw [ContinuousLinearMap.comp_apply,coreGraphProjection_on_row,bankGraph_inner_rows]
  by_cases hm : m ∈ coreAxialRows
  · simpa only [hm,ite_true,Finset.mem_inter,true_and] using bankGraph_inner_rows F G r m v u
  · simp [hm]

private theorem core_inter_tailBoundary : coreAxialRows ∩ tailBoundaryAxialRows = ∅ := by
  exact Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by
    obtain ⟨hc,ht⟩ := Finset.mem_inter.mp hr
    rw [mem_coreAxialRows] at hc
    rw [mem_tailBoundaryAxialRows] at ht
    omega

@[simp] theorem coreProjection_leftBoundary (u : formGraph 0) :
    coreGraphProjection (leftBoundaryOnGraph u) = leftBoundaryOnGraph u := by
  simpa only [Finset.inter_self,ContinuousLinearMap.comp_apply] using congrArg (fun T : GraphMap => T u)
    (coreProjection_comp_boundaryBank coreAxialRows tailBoundaryAxialRows)

@[simp] theorem coreProjection_rightBoundary (u : formGraph 0) :
    coreGraphProjection (rightBoundaryOnGraph u) = 0 := by
  simpa [core_inter_tailBoundary,boundaryBankOnGraph,axialBoundaryBank] using
    congrArg (fun T : GraphMap => T u) (coreProjection_comp_boundaryBank tailBoundaryAxialRows coreAxialRows)

@[simp] theorem leftBoundary_coreProjection (u : formGraph 0) :
    leftBoundaryOnGraph (coreGraphProjection u) = 0 := by
  simpa [core_inter_tailBoundary,boundaryBankOnGraph,axialBoundaryBank] using
    congrArg (fun T : GraphMap => T u) (boundaryBank_comp_coreProjection coreAxialRows tailBoundaryAxialRows)

@[simp] theorem rightBoundary_coreProjection (u : formGraph 0) :
    rightBoundaryOnGraph (coreGraphProjection u) = rightBoundaryOnGraph u := by
  simpa only [Finset.inter_self,ContinuousLinearMap.comp_apply] using congrArg (fun T : GraphMap => T u)
    (boundaryBank_comp_coreProjection tailBoundaryAxialRows coreAxialRows)

@[simp] theorem leftBoundary_exteriorProjection (u : formGraph 0) :
    leftBoundaryOnGraph (exteriorGraphProjection u) = leftBoundaryOnGraph u := by
  simp only [exteriorGraphProjection,sub_apply,one_apply_eq_self,map_sub,leftBoundary_coreProjection,sub_zero]

@[simp] theorem exteriorProjection_leftBoundary (u : formGraph 0) :
    exteriorGraphProjection (leftBoundaryOnGraph u) = 0 := by
  simp only [exteriorGraphProjection,sub_apply,one_apply_eq_self,coreProjection_leftBoundary,sub_self]

@[simp] theorem exteriorProjection_rightBoundary (u : formGraph 0) :
    exteriorGraphProjection (rightBoundaryOnGraph u) = rightBoundaryOnGraph u := by
  simp only [exteriorGraphProjection,sub_apply,one_apply_eq_self,coreProjection_rightBoundary,sub_zero]

private theorem exteriorGraphProjection_adjoint :
    exteriorGraphProjection.adjoint = exteriorGraphProjection := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (exteriorGraphProjection u) v = inner ℂ u (exteriorGraphProjection v)
  simp only [exteriorGraphProjection,sub_apply,one_apply_eq_self,inner_sub_left,inner_sub_right]
  rw [← ContinuousLinearMap.adjoint_inner_right,coreGraphProjection_adjoint]

def coreGraphBlock (T : GraphMap) : GraphMap :=
  coreGraphProjection.comp (T.comp coreGraphProjection)

def exteriorGraphBlock (T : GraphMap) : GraphMap :=
  exteriorGraphProjection.comp (T.comp exteriorGraphProjection)

/-- Extend the exterior compression by identity on the core, so a
single inverse acts on the original physical form graph. -/
def exteriorGraphReference (T : GraphMap) : GraphMap :=
  exteriorGraphBlock T+coreGraphProjection

theorem normalizedPencil_eq_graph_blocks_add_boundary (e : ℝ) (β : Fin 2 → ℝ) :
    let T := normalizedPencil e β
    T = coreGraphBlock T+exteriorGraphBlock T+leftBoundaryOnGraph+rightBoundaryOnGraph := by
  dsimp only
  nth_rw 1 [normalizedPencil_eq_core_exterior_add_boundary e β]
  simp only [coreGraphBlock,exteriorGraphBlock,coreGraphProjection_adjoint,
    exteriorGraphProjection_adjoint,boundaryBankOnGraph,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add,add_assoc]

private theorem normalizedPencil_core_kernel_eq (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : normalizedPencil e β u = 0) :
    coreGraphBlock (normalizedPencil e β) (coreGraphProjection u) +
      leftBoundaryOnGraph (exteriorGraphProjection u) = 0 := by
  have hS := congrArg (fun A : GraphMap => A u) (normalizedPencil_eq_graph_blocks_add_boundary e β)
  have h := congrArg coreGraphProjection (hS.symm.trans hu)
  simpa only [add_apply,map_add,map_zero,coreGraphBlock,exteriorGraphBlock,
    ContinuousLinearMap.comp_apply,coreProjection_leftBoundary,coreProjection_rightBoundary,
    coreGraphProjection_idempotent,core_exterior_apply,add_zero,leftBoundary_exteriorProjection] using h

private theorem normalizedPencil_exterior_kernel_eq (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : normalizedPencil e β u = 0) :
    exteriorGraphReference (normalizedPencil e β) (exteriorGraphProjection u) +
      rightBoundaryOnGraph (coreGraphProjection u) = 0 := by
  have hS := congrArg (fun A : GraphMap => A u) (normalizedPencil_eq_graph_blocks_add_boundary e β)
  have h := congrArg exteriorGraphProjection (hS.symm.trans hu)
  simpa only [add_apply,map_add,map_zero,exteriorGraphReference,coreGraphBlock,exteriorGraphBlock,
    ContinuousLinearMap.comp_apply,exteriorProjection_leftBoundary,exteriorProjection_rightBoundary,
    exteriorGraphProjection_idempotent,exterior_core_apply,core_exterior_apply,
    rightBoundary_coreProjection,add_zero,zero_add] using h

/-- The actual exterior component of every physical kernel vector is
the exact exterior inverse applied to the boundary forcing. -/
theorem physicalKernel_exterior_elimination (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : normalizedPencil e β u = 0) (A : formGraph 0 ≃L[ℂ] formGraph 0)
    (hA : A.toContinuousLinearMap = exteriorGraphReference (normalizedPencil e β)) :
    exteriorGraphProjection u = -A.symm (rightBoundaryOnGraph (coreGraphProjection u)) := by
  have h := normalizedPencil_exterior_kernel_eq e β u hu
  rw [← hA] at h
  change A (exteriorGraphProjection u)+rightBoundaryOnGraph (coreGraphProjection u) = 0 at h
  have he := congrArg A.symm (eq_neg_of_add_eq_zero_left h)
  simpa only [A.symm_apply_apply,map_neg] using he

/-- The actual four-row value of a physical kernel solves the exact
core Schur equation involving the literal two boundary hop banks. -/
theorem physicalKernel_exactSchur (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : normalizedPencil e β u = 0) (A : formGraph 0 ≃L[ℂ] formGraph 0)
    (hA : A.toContinuousLinearMap = exteriorGraphReference (normalizedPencil e β)) :
    (coreGraphBlock (normalizedPencil e β) -
      leftBoundaryOnGraph.comp (A.symm.toContinuousLinearMap.comp rightBoundaryOnGraph))
        (coreGraphProjection u) = 0 := by
  have h := normalizedPencil_core_kernel_eq e β u hu
  rw [physicalKernel_exterior_elimination e β u hu A hA,map_neg,← sub_eq_add_neg] at h
  exact h

/-- The core projection detects a nonzero physical kernel once the
literal exterior reference is invertible. -/
theorem physicalKernel_detected_by_core (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : normalizedPencil e β u = 0) (A : formGraph 0 ≃L[ℂ] formGraph 0)
    (hA : A.toContinuousLinearMap = exteriorGraphReference (normalizedPencil e β))
    (hCore : coreGraphProjection u = 0) : u = 0 := by
  have h := physicalKernel_exterior_elimination e β u hu A hA
  rw [hCore,map_zero,map_zero,neg_zero,exteriorGraphProjection,sub_apply,one_apply_eq_self,hCore,sub_zero] at h
  exact h

end PeriodicAcoustic.Class63
