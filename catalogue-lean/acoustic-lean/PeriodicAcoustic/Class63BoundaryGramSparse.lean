import PeriodicAcoustic.Class63LiftFiniteEntries

/-! Local exterior targets suffice to evaluate each boundary Gram entry. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class63

def incidentExteriorLabels (F : Finset TransverseIndex) (m : TransverseIndex) : Finset TransverseIndex :=
  (liftFrequencyBox.image fun q => m-q) \ F

theorem incidentExteriorLabels_subset (F : Finset TransverseIndex) {m : TransverseIndex}
    (hm : m ∈ F) : incidentExteriorLabels F m ⊆ boundaryTransverseLabels F := by
  intro n hn
  obtain ⟨hq,hnF⟩ := Finset.mem_sdiff.mp hn
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨m,hm,hq⟩,hnF⟩

/-- A local entry evaluates at most one translated Fourier box of
exterior labels instead of the union along the entire disk boundary. -/
def sparseBoundaryGramEntry (F : Finset TransverseIndex) (I J : LiftRow × TransverseIndex) : GaussianRat :=
  ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels F I.2,
    liftedPotentialCoefficient (I.2-n) I.1 t*star (liftedPotentialCoefficient (J.2-n) J.1 t)

theorem sparseBoundaryGramEntry_eq (F : Finset TransverseIndex) (I J : LiftRow × TransverseIndex)
    (hI : I.2 ∈ F) : sparseBoundaryGramEntry F I J = boundaryGramEntry F I J := by
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_subset (incidentExteriorLabels_subset F hI)
  intro n hn hni
  have hz : liftedPotentialCoefficient (I.2-n) I.1 t = 0 := by
    apply liftedPotentialCoefficient_zero_outside
    intro hq
    exact hni (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨I.2-n,hq,by abel⟩,(Finset.mem_sdiff.mp hn).2⟩)
  rw [hz,zero_mul]

def sparseFiniteComparisonEntry (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) : GaussianRat :=
  let u : LiftRow × TransverseIndex := (I.1,I.2)
  let v : LiftRow × TransverseIndex := (J.1,J.2)
  let s : ℚ := if upper then 1 else -1
  liftedFourierEntry r r.midpoint u v +
    QuadraticAlgebra.C s *
      ((if I = J then QuadraticAlgebra.C r.radius else 0) +
        QuadraticAlgebra.C r.exteriorInverseBound*sparseBoundaryGramEntry (transverseDisk r) u v)

theorem sparseFiniteComparisonEntry_eq (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) :
    sparseFiniteComparisonEntry r upper I J = finiteComparisonEntry r upper I J := by
  unfold sparseFiniteComparisonEntry finiteComparisonEntry
  dsimp only
  rw [sparseBoundaryGramEntry_eq _ _ _ I.2.property]

end PeriodicAcoustic.Class63
