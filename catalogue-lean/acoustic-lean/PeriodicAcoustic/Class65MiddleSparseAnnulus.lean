import PeriodicAcoustic.Class65MiddleAnnulusComparison
import PeriodicAcoustic.Class63BoundaryGramSparse

/-! Exact sparsity of the archive lower matrix. Only exterior targets
incident to the first core label can contribute to the reciprocal Gram. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

def sparseWeightedExteriorGram (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : LiftRow × TransverseIndex) : GaussianRat :=
  ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels F I.2,
    QuadraticAlgebra.C ((r.exteriorWeight F n t)⁻¹) *
      rotatedLiftPotential (I.2-n) I.1 t * star (rotatedLiftPotential (J.2-n) J.1 t)

theorem sparseWeightedExteriorGram_eq (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : LiftRow × TransverseIndex) (hI : I.2 ∈ F) :
    r.sparseWeightedExteriorGram F I J = r.weightedExteriorGram F I J := by
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_subset (incidentExteriorLabels_subset F hI)
  intro n hn hNot
  have hq : I.2-n ∉ liftFrequencyBox := by
    intro hq
    apply hNot
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨I.2-n,hq,by abel⟩,(Finset.mem_sdiff.mp hn).2⟩
  rw [rotatedLiftPotential_zero_outside _ _ _ hq,mul_zero,zero_mul]

def sparseAnnulusLowerEntry (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : AnnulusCoreIndex F) : GaussianRat :=
  let u : LiftRow × TransverseIndex := (I.1,I.2.val)
  let v : LiftRow × TransverseIndex := (J.1,J.2.val)
  rotatedLiftPotential (u.2-v.2) u.1 v.1 +
    (if I = J then QuadraticAlgebra.C (r.coreDiagonalCorrection u) else 0) -
    r.sparseWeightedExteriorGram F u v

theorem sparseAnnulusLowerEntry_eq (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : AnnulusCoreIndex F) :
    r.sparseAnnulusLowerEntry F I J = r.annulusLowerEntry F I J := by
  simp only [sparseAnnulusLowerEntry,annulusLowerEntry]
  rw [sparseWeightedExteriorGram_eq _ _ _ _ I.2.prop]

/-- A source graph edge is needed only for a direct coupling or a common
nonzero exterior column. -/
theorem sparseAnnulusLowerEntry_eq_zero_of_no_edge (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : AnnulusCoreIndex F) (hOff : I ≠ J)
    (hDirect : rotatedLiftPotential (I.2.val-J.2.val) I.1 J.1 = 0)
    (hCommon : ∀ t : LiftRow, ∀ n ∈ incidentExteriorLabels F I.2.val,
      rotatedLiftPotential (I.2.val-n) I.1 t = 0 ∨ rotatedLiftPotential (J.2.val-n) J.1 t = 0) :
    r.sparseAnnulusLowerEntry F I J = 0 := by
  simp only [sparseAnnulusLowerEntry,hOff,ite_false,hDirect,add_zero,zero_sub,neg_eq_zero]
  unfold sparseWeightedExteriorGram
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro n hn
  rcases hCommon t n hn with h|h <;> simp [h]

end PeriodicAcoustic.Class65.MiddleWindowRow
