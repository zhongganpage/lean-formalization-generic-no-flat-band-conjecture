import PeriodicAcoustic.Class53FiniteComparisons

/-! The lower comparison eventually has exactly the original stencil
pairing against each fixed finite Fourier test. -/

noncomputable section

open UnitAddTorus Filter
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class53

/-- All reached outputs whose inputs remain in the finite set. -/
def retainedMatrixOutputs (L : MatrixStencil) (F : Finset Index) : Finset Index :=
  (matrixReachedOutputs L F).filter (fun l => L.all fun p => decide (l-p.1 ∈ F))

theorem mem_retainedMatrixOutputs_iff (L : MatrixStencil) (F : Finset Index) (l : Index) :
    l ∈ retainedMatrixOutputs L F ↔ l ∈ matrixReachedOutputs L F ∧ retainMatrixOutput L F l := by
  simp [retainedMatrixOutputs,List.all_eq_true,retainMatrixOutput]

/-- The finite set containing the test inputs and the other inputs of
every square touched by the test. -/
def matrixTestNeighborhood (L : MatrixStencil) (P : Finset Index) : Finset Index :=
  P ∪ (matrixReachedOutputs L P).biUnion fun l => (L.map fun p => l-p.1).toFinset

theorem testReached_retained_of_neighborhood (L : MatrixStencil) (P F : Finset Index)
    (h : matrixTestNeighborhood L P ⊆ F) :
    matrixReachedOutputs L P ⊆ retainedMatrixOutputs L F := by
  intro l hl
  obtain ⟨r,hr,hlr⟩ := Finset.mem_biUnion.mp hl
  have hrF : r ∈ F := h (Finset.mem_union_left _ hr)
  apply (mem_retainedMatrixOutputs_iff L F l).mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨r,hrF,hlr⟩,?_⟩
  intro p hp
  apply h
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩)

theorem retainedMatrixOutputs_pair_eq (L : MatrixStencil) (k : Phase) (P F : Finset Index)
    (test input : Index → ℂ) (htest : ∀ r ∉ P, test r = 0)
    (hF : matrixTestNeighborhood L P ⊆ F) :
    (∑ l ∈ retainedMatrixOutputs L F, ∑ i,
      conj (finiteMatrixStencilRow L k F (fun r => test r) l i)*
        finiteMatrixStencilRow L k F (fun r => input r) l i) =
      ∑' l, ∑ i, conj (matrixStencilRow L k test l i)*matrixStencilRow L k input l i := by
  rw [tsum_eq_sum (s := retainedMatrixOutputs L F)]
  · apply Finset.sum_congr rfl
    intro l hl
    have hRet := ((mem_retainedMatrixOutputs_iff L F l).mp hl).2
    apply Finset.sum_congr rfl
    intro i _
    rw [finiteMatrixStencilRow_eq_of_retained L k F test l i hRet,
      finiteMatrixStencilRow_eq_of_retained L k F input l i hRet]
  · intro l hl
    have hl' : l ∉ matrixReachedOutputs L P :=
      fun hm => hl (testReached_retained_of_neighborhood L P F hF hm)
    apply Finset.sum_eq_zero
    intro i _
    rw [← finiteMatrixStencilRow_eq_of_supported L k P test htest,
      finiteMatrixStencilRow_zero_of_not_reached L k P _ _ _ hl',map_zero,zero_mul]

theorem eventually_finset_subset_of_exhaustion {α : Type*} (s : Filter α)
    (F : α → Finset Index) (hExhaust : ∀ r : Index, ∀ᶠ a in s, r ∈ F a) (R : Finset Index) :
    ∀ᶠ a in s, R ⊆ F a := by
  classical
  induction R using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => Finset.empty_subset _
  | @insert r R hr hR =>
    filter_upwards [hExhaust r,hR] with a ha haR
    exact Finset.insert_subset ha haR

/-- Exhausting finite sets retain the exact tested rows from some stage
onward, with no constraint on the comparison input. -/
theorem eventually_retainedMatrixOutputs_pair_eq_of_exhaustion {α : Type*} (s : Filter α)
    (F : α → Finset Index) (hExhaust : ∀ r : Index, ∀ᶠ a in s, r ∈ F a)
    (L : MatrixStencil) (k : Phase) (P : Finset Index) (test : Index → ℂ)
    (htest : ∀ r ∉ P, test r = 0) :
    ∀ᶠ a in s, ∀ input : Index → ℂ,
      (∑ l ∈ retainedMatrixOutputs L (F a), ∑ i,
        conj (finiteMatrixStencilRow L k (F a) (fun r => test r) l i)*
          finiteMatrixStencilRow L k (F a) (fun r => input r) l i) =
        ∑' l, ∑ i, conj (matrixStencilRow L k test l i)*matrixStencilRow L k input l i := by
  filter_upwards [eventually_finset_subset_of_exhaustion s F hExhaust (matrixTestNeighborhood L P)]
    with a ha
  intro input
  exact retainedMatrixOutputs_pair_eq L k P (F a) test input htest ha

end PeriodicAcoustic.Class53
