import PeriodicAcoustic.Class63FiniteRowsCompression

/-! Orthogonal decompositions of nested finite Fourier sections. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Insert in the full lattice and restrict to the target section. -/
def finiteRowsTransfer (F S : Finset α) :
    SectionCoordinates ι F →L[ℂ] SectionCoordinates ι S :=
  (finiteRowsSection S).comp (finiteRowsInsertIsometry F).toContinuousLinearMap

theorem finiteRowsTransfer_apply (F S : Finset α) (x : SectionCoordinates ι F)
    (j : ι × {m // m ∈ S}) :
    finiteRowsTransfer F S x j = if h : j.2.val ∈ F then x (j.1,⟨j.2.val,h⟩) else 0 := by
  change finiteRowsSection S (finiteRowsInsert F x) j = _
  rw [finiteRowsSection_eq_restrict]
  exact finiteRowsInsertValue_apply F x j.1 j.2.val

theorem finiteRowsTransfer_adjoint (F S : Finset α) :
    (finiteRowsTransfer (ι := ι) F S).adjoint = finiteRowsTransfer S F := by
  simp only [finiteRowsTransfer,finiteRowsSection,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem finiteRowsTransfer_norm_le (F S : Finset α) :
    ‖finiteRowsTransfer (ι := ι) F S‖ ≤ 1 := by
  unfold finiteRowsTransfer
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa only [one_mul] using mul_le_mul (finiteRowsSection_norm_le (ι := ι) S)
    ((finiteRowsInsertIsometry (ι := ι) F).norm_toContinuousLinearMap_le) (norm_nonneg _) zero_le_one


theorem finiteRowsTransfer_retract (F S : Finset α) (hF : F ⊆ S)
    (x : SectionCoordinates ι F) :
    finiteRowsTransfer S F (finiteRowsTransfer F S x) = x := by
  apply PiLp.ext
  intro j
  rw [finiteRowsTransfer_apply,dite_eq_left (hF j.2.property),finiteRowsTransfer_apply,
    dite_eq_left j.2.property]

theorem finiteRowsTransfer_disjoint (F E S : Finset α)
    (hE : E ⊆ S) (hDisj : Disjoint F E) (x : SectionCoordinates ι F) :
    finiteRowsTransfer S E (finiteRowsTransfer F S x) = 0 := by
  apply PiLp.ext
  intro j
  have h : j.2.val ∉ F := fun h => Finset.disjoint_left.mp hDisj h j.2.property
  rw [finiteRowsTransfer_apply,dite_eq_left (hE j.2.property),finiteRowsTransfer_apply,
    dite_eq_right h]
  rfl

theorem finiteRowsTransfer_inner_isometry (F S : Finset α) (hF : F ⊆ S)
    (x y : SectionCoordinates ι F) :
    inner ℂ (finiteRowsTransfer F S x) (finiteRowsTransfer F S y) = inner ℂ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_right,finiteRowsTransfer_adjoint,
    finiteRowsTransfer_retract F S hF]

theorem finiteRowsTransfer_inner_disjoint (F E S : Finset α)
    (hF : F ⊆ S) (hDisj : Disjoint F E)
    (x : SectionCoordinates ι F) (y : SectionCoordinates ι E) :
    inner ℂ (finiteRowsTransfer F S x) (finiteRowsTransfer E S y) = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right,finiteRowsTransfer_adjoint,
    finiteRowsTransfer_disjoint E F S hF hDisj.symm,inner_zero_right]

def finiteRowsPartitionEquiv (F E S : Finset α)
    (hF : F ⊆ S) (hE : E ⊆ S) (hDisj : Disjoint F E) (hCover : F ∪ E = S) :
    (SectionCoordinates ι F × SectionCoordinates ι E) ≃ₗ[ℂ] SectionCoordinates ι S where
  toFun x := finiteRowsTransfer F S x.1+finiteRowsTransfer E S x.2
  invFun x := (finiteRowsTransfer S F x,finiteRowsTransfer S E x)
  left_inv x := by
    apply Prod.ext
    · change finiteRowsTransfer S F (finiteRowsTransfer F S x.1+finiteRowsTransfer E S x.2) = x.1
      rw [map_add,finiteRowsTransfer_retract F S hF,finiteRowsTransfer_disjoint E F S hF hDisj.symm,add_zero]
    · change finiteRowsTransfer S E (finiteRowsTransfer F S x.1+finiteRowsTransfer E S x.2) = x.2
      rw [map_add,finiteRowsTransfer_retract E S hE,finiteRowsTransfer_disjoint F E S hE hDisj,zero_add]
  right_inv x := by
    apply PiLp.ext
    intro j
    change (finiteRowsTransfer F S (finiteRowsTransfer S F x) +
      finiteRowsTransfer E S (finiteRowsTransfer S E x)) j = x j
    rw [PiLp.add_apply,finiteRowsTransfer_apply,finiteRowsTransfer_apply]
    have hm : j.2.val ∈ F ∪ E := by rw [hCover]; exact j.2.property
    rcases Finset.mem_union.mp hm with h | h
    · have h' := fun hh => Finset.disjoint_left.mp hDisj h hh
      rw [dite_eq_left h,dite_eq_right h',add_zero,finiteRowsTransfer_apply,dite_eq_left j.2.property]
    · have h' := fun hh => Finset.disjoint_left.mp hDisj hh h
      rw [dite_eq_left h,dite_eq_right h',zero_add,finiteRowsTransfer_apply,dite_eq_left j.2.property]
  map_add' x y := by
    dsimp only [Prod.fst_add,Prod.snd_add]
    simp only [map_add]
    abel
  map_smul' c x := by
    simp [smul_add]

theorem finiteRowsPartitionEquiv_inner (F E S : Finset α)
    (hF : F ⊆ S) (hE : E ⊆ S) (hDisj : Disjoint F E) (hCover : F ∪ E = S)
    (x y : SectionCoordinates ι F × SectionCoordinates ι E) :
    inner ℂ (finiteRowsPartitionEquiv F E S hF hE hDisj hCover x)
      (finiteRowsPartitionEquiv F E S hF hE hDisj hCover y) =
      inner ℂ x.1 y.1+inner ℂ x.2 y.2 := by
  change inner ℂ (finiteRowsTransfer F S x.1+finiteRowsTransfer E S x.2)
    (finiteRowsTransfer F S y.1+finiteRowsTransfer E S y.2) = _
  simp only [inner_add_left,inner_add_right,finiteRowsTransfer_inner_isometry F S hF,
    finiteRowsTransfer_inner_isometry E S hE,finiteRowsTransfer_inner_disjoint F E S hF hDisj,
    finiteRowsTransfer_inner_disjoint E F S hE hDisj.symm,add_zero,zero_add]

end PeriodicAcoustic.Class63
