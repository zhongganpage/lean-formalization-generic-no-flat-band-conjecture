import PeriodicAcoustic.Class63FiniteRowsPartition
import PeriodicAcoustic.Class63FiniteLiteralLift

/-! Exact inclusions and mixed potential entries for nested sections. -/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class63

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem finiteRowsInsert_transfer_of_subset (F S : Finset α) (hF : F ⊆ S)
    (x : SectionCoordinates ι F) :
    finiteRowsInsert S (finiteRowsTransfer F S x) = finiteRowsInsert F x := by
  apply PiLp.ext
  intro r
  apply lp.ext
  funext m
  change finiteRowsInsertValue S (finiteRowsTransfer F S x) r m = finiteRowsInsertValue F x r m
  rw [finiteRowsInsertValue_apply,finiteRowsInsertValue_apply]
  by_cases h : m ∈ S
  · rw [dite_eq_left h,finiteRowsTransfer_apply]
  · have h' : m ∉ F := fun hF' => h (hF hF')
    rw [dite_eq_right h,dite_eq_right h']

theorem finiteRowsTransfer_section_of_subset (F S : Finset α) (hF : F ⊆ S)
    (x : SectionRows ι α) :
    finiteRowsTransfer S F (finiteRowsSection S x) = finiteRowsSection F x := by
  apply PiLp.ext
  intro j
  rw [finiteRowsTransfer_apply,dite_eq_left (hF j.2.property),finiteRowsSection_eq_restrict,
    finiteRowsSection_eq_restrict]
  rfl

open Class59

def finiteLiftCrossPotential (F E : Finset TransverseIndex) :
    FiniteLiftRows E →L[ℂ] FiniteLiftRows F :=
  (finiteRowsSection F).comp (liftPotentialOperator.comp (finiteRowsInsertIsometry E).toContinuousLinearMap)

theorem finiteLiftCrossPotential_apply (F E : Finset TransverseIndex)
    (x : FiniteLiftRows E) (j : LiftRow × {m // m ∈ F}) :
    finiteLiftCrossPotential F E x j =
      liftPotentialOperator (finiteRowsInsert E x) j.1 j.2.val := by
  change finiteRowsSection F (liftPotentialOperator (finiteRowsInsert E x)) j = _
  rw [finiteRowsSection_eq_restrict]
  rfl

theorem finiteLiftOperator_transfer_same (F S : Finset TransverseIndex) (hF : F ⊆ S)
    (r : WindowRow) (e : ℝ) (x : FiniteLiftRows F) :
    finiteRowsTransfer S F (finiteLiftOperator S r e (finiteRowsTransfer F S x)) =
      finiteLiftOperator F r e x := by
  apply PiLp.ext
  intro j
  rw [finiteRowsTransfer_apply,dite_eq_left (hF j.2.property),
    finiteLiftOperator_apply,finiteLiftOperator_apply,
    finiteRowsTransfer_apply,dite_eq_left j.2.property,finiteRowsInsert_transfer_of_subset F S hF]

theorem finiteLiftOperator_transfer_cross (F E S : Finset TransverseIndex)
    (hF : F ⊆ S) (hE : E ⊆ S) (hFE : Disjoint F E)
    (r : WindowRow) (e : ℝ) (x : FiniteLiftRows E) :
    finiteRowsTransfer S F (finiteLiftOperator S r e (finiteRowsTransfer E S x)) =
      finiteLiftCrossPotential F E x := by
  apply PiLp.ext
  intro j
  have he : j.2.val ∉ E := fun h => Finset.disjoint_left.mp hFE j.2.property h
  rw [finiteRowsTransfer_apply,dite_eq_left (hF j.2.property),
    finiteLiftOperator_apply,finiteLiftCrossPotential_apply,
    finiteRowsTransfer_apply,dite_eq_right he,mul_zero,zero_add,
    finiteRowsInsert_transfer_of_subset E S hE]

theorem liftPotentialOperator_insert_zero_off_boundary (F : Finset TransverseIndex)
    (x : FiniteLiftRows F) (r : LiftRow) {m : TransverseIndex}
    (hm : m ∉ F) (hb : m ∉ boundaryTransverseLabels F) :
    liftPotentialOperator (finiteRowsInsert F x) r m = 0 := by
  rw [liftPotentialOperator_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : m-q ∈ F
  · have h0 := liftedPotentialCoefficient_zero_off_boundary F hq hm hb j r
    have hc : (-q : TransverseIndex) = (m-q)-m := by abel
    have hC := liftedPotentialCoefficient_neg q r j
    rw [hc,h0,map_zero] at hC
    have h := congrArg conj hC
    simp only [map_zero,Complex.conj_conj] at h
    rw [← h,zero_mul]
  · change (liftedPotentialCoefficient q r j).toComplex * finiteRowsInsertValue F x j (m-q) = 0
    rw [finiteRowsInsertValue_apply,dite_eq_right hq,mul_zero]

theorem finiteLiftCrossPotential_through_boundary (F E : Finset TransverseIndex)
    (hFE : Disjoint F E) (x : FiniteLiftRows F) :
    finiteLiftCrossPotential E F x =
      finiteRowsTransfer (boundaryTransverseLabels F) E
        (finiteLiftCrossPotential (boundaryTransverseLabels F) F x) := by
  apply PiLp.ext
  intro j
  rw [finiteLiftCrossPotential_apply,finiteRowsTransfer_apply]
  by_cases hb : j.2.val ∈ boundaryTransverseLabels F
  · rw [dite_eq_left hb,finiteLiftCrossPotential_apply]
  · have hf : j.2.val ∉ F := fun h => Finset.disjoint_left.mp hFE h j.2.property
    rw [dite_eq_right hb,liftPotentialOperator_insert_zero_off_boundary F x j.1 hf hb]

end PeriodicAcoustic.Class63
