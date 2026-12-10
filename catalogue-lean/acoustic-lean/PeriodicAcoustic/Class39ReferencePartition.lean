import PeriodicAcoustic.Class38FiniteReferenceInverse

/-! The Class 39 reference keeps every central row, including zero, and
takes the actual physical compressions on the two exterior tails. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class38

attribute [local instance] circleHaarMeasureSpace

abbrev HalfShiftReferenceBlock (N : ℕ) :=
  ↥(Finset.Icc (-(N:ℤ)-1) ((N:ℤ)+1))

theorem finiteReferenceLabel_mem_all (N : ℕ) (m : ℤ) :
    finiteReferenceLabel N m ∈ Finset.Icc (-(N:ℤ)-1) ((N:ℤ)+1) := by
  apply Finset.mem_Icc.mpr
  unfold finiteReferenceLabel
  exact ⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩

theorem sum_halfShiftReferenceProjection (N : ℕ) (u : formGraph 0) :
    (∑ r : HalfShiftReferenceBlock N, finiteReferenceGraphProjection N r u) = u := by
  classical
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp_rw [← coefficientCLM_apply n]
  simp only [map_sum,coefficientCLM_apply,finiteReferenceGraphProjection_coeff]
  let r : HalfShiftReferenceBlock N := ⟨finiteReferenceLabel N (n 0),finiteReferenceLabel_mem_all N (n 0)⟩
  rw [Finset.sum_eq_single r]
  · exact ite_eq_left rfl
  · intro m _ hm
    apply ite_eq_right
    intro he
    exact hm (Subtype.ext he.symm)
  · simp

def halfShiftReferenceBlockPencil (N : ℕ)
    (Tout Tin : formGraph 0 →L[ℂ] formGraph 0) (r : ℤ) : formGraph 0 →L[ℂ] formGraph 0 :=
  if |r| ≤ (N:ℤ) then Tin else Tout

def halfShiftReferencePencil (N : ℕ) (Tout Tin : formGraph 0 →L[ℂ] formGraph 0) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  ∑ r : HalfShiftReferenceBlock N, (finiteReferenceGraphProjection N r).adjoint.comp
    ((halfShiftReferenceBlockPencil N Tout Tin r).comp (finiteReferenceGraphProjection N r))

theorem halfShiftReferencePencil_inner (N : ℕ) (Tout Tin : formGraph 0 →L[ℂ] formGraph 0)
    (v u : formGraph 0) :
    inner ℂ v (halfShiftReferencePencil N Tout Tin u) =
      ∑ r : HalfShiftReferenceBlock N,
        inner ℂ (finiteReferenceGraphProjection N r v)
          (halfShiftReferenceBlockPencil N Tout Tin r (finiteReferenceGraphProjection N r u)) := by
  simp only [halfShiftReferencePencil,sum_apply,inner_sum,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem halfShiftReferencePencil_inner_block (N : ℕ) (Tout Tin : formGraph 0 →L[ℂ] formGraph 0)
    (r : HalfShiftReferenceBlock N) (v : formGraph 0) (u : finiteBlockGraph N r) :
    inner ℂ v (halfShiftReferencePencil N Tout Tin u.1) =
      inner ℂ (finiteReferenceGraphProjection N r v) (halfShiftReferenceBlockPencil N Tout Tin r u.1) := by
  classical
  rw [halfShiftReferencePencil_inner,Finset.sum_eq_single r]
  · rw [finiteBlockGraph_projection_self]
  · intro m _ hm
    rw [finiteBlockGraph_projection_other N (fun h => hm (Subtype.ext h)) u,map_zero,inner_zero_right]
  · simp

theorem halfShiftReferencePencil_inner_block_test (N : ℕ) (Tout Tin : formGraph 0 →L[ℂ] formGraph 0)
    (r : HalfShiftReferenceBlock N) (v : finiteBlockGraph N r) (u : formGraph 0) :
    inner ℂ v.1 (halfShiftReferencePencil N Tout Tin u) =
      inner ℂ v.1 (halfShiftReferenceBlockPencil N Tout Tin r (finiteReferenceGraphProjection N r u)) := by
  classical
  rw [halfShiftReferencePencil_inner,Finset.sum_eq_single r]
  · rw [finiteBlockGraph_projection_self]
  · intro m _ hm
    rw [finiteBlockGraph_projection_other N (fun h => hm (Subtype.ext h)) v,inner_zero_left]
  · simp

def halfShiftGraphSum {N : ℕ}
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) :
    CellL2 →L[ℂ] formGraph 0 :=
  ∑ r : HalfShiftReferenceBlock N, (finiteBlockGraph N r).subtypeL.comp (S r)

def halfShiftValueSum {N : ℕ}
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) :
    CellL2 →L[ℂ] CellL2 :=
  (formGraphValue 0).comp (halfShiftGraphSum S)

theorem halfShiftGraphSum_apply {N : ℕ}
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) (f : CellL2) :
    halfShiftGraphSum S f = ∑ r : HalfShiftReferenceBlock N, (S r f).1 := by
  simp only [halfShiftGraphSum,sum_apply,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply]

theorem halfShiftValueSum_apply {N : ℕ}
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) (f : CellL2) :
    halfShiftValueSum S f = ∑ r : HalfShiftReferenceBlock N, finiteBlockValue N r (S r f) := by
  simp only [halfShiftValueSum,ContinuousLinearMap.comp_apply,halfShiftGraphSum_apply,map_sum,finiteBlockValue_apply]

theorem halfShiftGraphSum_block {N : ℕ}
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (r : HalfShiftReferenceBlock N) (f : CellL2) :
    finiteReferenceGraphProjection N r (halfShiftGraphSum S f) = (S r f).1 := by
  classical
  rw [halfShiftGraphSum_apply,map_sum,Finset.sum_eq_single r]
  · exact finiteBlockGraph_projection_self N r (S r f)
  · intro m _ hm
    exact finiteBlockGraph_projection_other N (fun h => hm (Subtype.ext h.symm)) (S m f)
  · simp

end PeriodicAcoustic.Class39
