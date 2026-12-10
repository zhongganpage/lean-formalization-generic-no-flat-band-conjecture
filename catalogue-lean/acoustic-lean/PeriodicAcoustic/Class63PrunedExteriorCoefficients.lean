import PeriodicAcoustic.Class63LiftCoefficientTable

/-! Keep the first row's nonzero exterior coefficients for reuse in
adjacency tests and exact boundary Gram entries. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class63

private def exteriorTargets (r : WindowRow) (I : FiniteLiftIndex r) :
    Finset (TransverseIndex × LiftRow) :=
  (incidentExteriorLabels (transverseDisk r) I.2).product Finset.univ

private def exteriorCoefficient (tab : Array GaussianRat) {r : WindowRow} (I : FiniteLiftIndex r)
    (p : TransverseIndex × LiftRow) : GaussianRat :=
  coefficientFromTable tab (I.2-p.1) I.1 p.2

private def attachCoefficient {α β : Type*} (f : α → β) : α ↪ α × β where
  toFun p := (p,f p)
  inj' _ _ h := congrArg Prod.fst h

private def weightedTargets {α β : Type*} [Zero β] [DecidableEq β]
    (targets : Finset α) (f : α → β) : Finset (α × β) :=
  (targets.filter fun p => f p ≠ 0).map (attachCoefficient f)

private theorem weightedTargets_overlap {α β : Type*} [Zero β] [DecidableEq β]
    (targets : Finset α) (f g : α → β) :
    ((weightedTargets targets f).filter fun q => g q.1 ≠ 0).Nonempty ↔
      (targets.filter fun p => f p ≠ 0 ∧ g p ≠ 0).Nonempty := by
  simp only [Finset.Nonempty,weightedTargets,Finset.mem_filter,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨p,⟨hp,hf⟩,rfl⟩,hg⟩
    exact ⟨p,hp,hf,hg⟩
  · rintro ⟨p,hp,hf,hg⟩
    exact ⟨(p,f p),⟨p,⟨hp,hf⟩,rfl⟩,hg⟩

/-- The stored target and coefficient for every nonzero entry in a row. -/
def prunedExteriorCoeffs (tab : Array GaussianRat) (r : WindowRow) (I : FiniteLiftIndex r) :
    Finset ((TransverseIndex × LiftRow) × GaussianRat) :=
  weightedTargets (exteriorTargets r I) (exteriorCoefficient tab I)

def prunedExteriorOverlap (tab : Array GaussianRat) {r : WindowRow}
    (C : Finset ((TransverseIndex × LiftRow) × GaussianRat)) (J : FiniteLiftIndex r) : Bool :=
  decide ((C.filter fun q => exteriorCoefficient tab J q.1 ≠ 0).Nonempty)

theorem prunedExteriorOverlap_eq_true (tab : Array GaussianRat) (r : WindowRow) (I J : FiniteLiftIndex r) :
    prunedExteriorOverlap tab (prunedExteriorCoeffs tab r I) J = true ↔
      (((incidentExteriorLabels (transverseDisk r) I.2).product Finset.univ).filter fun p =>
        coefficientFromTable tab (I.2-p.1) I.1 p.2 ≠ 0 ∧
          coefficientFromTable tab (J.2-p.1) J.1 p.2 ≠ 0).Nonempty := by
  unfold prunedExteriorOverlap
  rw [decide_eq_true_eq]
  exact weightedTargets_overlap (exteriorTargets r I) (exteriorCoefficient tab I)
    (exteriorCoefficient tab J)

def prunedExteriorGram (tab : Array GaussianRat) {r : WindowRow}
    (C : Finset ((TransverseIndex × LiftRow) × GaussianRat)) (J : FiniteLiftIndex r) : GaussianRat :=
  ∑ q ∈ C, q.2 * star (exteriorCoefficient tab J q.1)

theorem prunedExteriorGram_eq_sum (tab : Array GaussianRat) (r : WindowRow) (I J : FiniteLiftIndex r) :
    prunedExteriorGram tab (prunedExteriorCoeffs tab r I) J =
      ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels (transverseDisk r) I.2,
        coefficientFromTable tab (I.2-n) I.1 t*star (coefficientFromTable tab (J.2-n) J.1 t) := by
  calc
    _ = ∑ p ∈ (exteriorTargets r I).filter (fun p => exteriorCoefficient tab I p ≠ 0),
          exteriorCoefficient tab I p * star (exteriorCoefficient tab J p) := by
      rw [prunedExteriorGram,prunedExteriorCoeffs,weightedTargets,Finset.sum_map]
      rfl
    _ = ∑ p ∈ exteriorTargets r I,
          exteriorCoefficient tab I p * star (exteriorCoefficient tab J p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro p _
      by_cases h : exteriorCoefficient tab I p = 0 <;> simp [h]
    _ = _ := Finset.sum_product_right' (incidentExteriorLabels (transverseDisk r) I.2) Finset.univ
      (fun n t => coefficientFromTable tab (I.2-n) I.1 t *
        star (coefficientFromTable tab (J.2-n) J.1 t))

end PeriodicAcoustic.Class63
