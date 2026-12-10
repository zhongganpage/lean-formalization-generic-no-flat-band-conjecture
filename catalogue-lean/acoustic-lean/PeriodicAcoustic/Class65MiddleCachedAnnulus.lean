import PeriodicAcoustic.Class65MiddleArchivedCoefficientAt
import PeriodicAcoustic.Class65MiddleSparseAnnulus

/-! The integer archive coefficient table evaluates the core predicate
and the sparse lower entries exactly. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

def cachedSameSignLaurentCap (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m q : TransverseIndex) (i j : LiftRow) : ℚ :=
  if (i ≠ j ∨ q ≠ 0) ∧ m-q ∉ F ∧ r.liftRowSignature m i = r.liftRowSignature (m-q) j then
    gaussianCoefficientAbsBound (archivedRotatedCoefficientAt q i j)
  else 0

theorem cachedSameSignLaurentCap_eq (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m q : TransverseIndex) (i j : LiftRow) :
    r.cachedSameSignLaurentCap F m q i j = r.sameSignLaurentCap F m q i j := by
  simp only [cachedSameSignLaurentCap,sameSignLaurentCap,archivedRotatedCoefficientAt_eq]

def cachedExteriorRho (r : MiddleWindowRow) (F : Finset TransverseIndex) (m : TransverseIndex)
    (i : LiftRow) : ℚ :=
  -(r.liftRowSignature m i : ℚ)*(archivedRotatedCoefficientAt 0 i i).re+
    ∑ j : LiftRow, ∑ q ∈ liftFrequencyBox, r.cachedSameSignLaurentCap F m q i j

def cachedExteriorWeight (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m : TransverseIndex) (i : LiftRow) : ℚ :=
  (r.detuningNumerator m : ℚ)/12800-r.cachedExteriorRho F m i

theorem cachedExteriorWeight_eq (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m : TransverseIndex) (i : LiftRow) :
    r.cachedExteriorWeight F m i = r.exteriorWeight F m i := by
  simp only [cachedExteriorWeight,cachedExteriorRho,exteriorWeight,exteriorRho,
    archivedRotatedCoefficientAt_eq,cachedSameSignLaurentCap_eq]

def cachedAnnulusKeep (r : MiddleWindowRow) (m : TransverseIndex) : Prop :=
  r.detuningNumerator m ≤ 0 ∨ ∃ i, r.cachedExteriorWeight ∅ m i ≤ (r.pad : ℚ)

private instance (r : MiddleWindowRow) (m : TransverseIndex) :
    Decidable (r.cachedAnnulusKeep m) := by
  unfold cachedAnnulusKeep
  infer_instance

def cachedAnnulusCore (r : MiddleWindowRow) : Finset TransverseIndex :=
  middleCandidateBox.filter (fun m => r.detuningNumerator m ≤ 37*12800 ∧ r.cachedAnnulusKeep m)

theorem cachedAnnulusCore_eq (r : MiddleWindowRow) :
    r.cachedAnnulusCore = r.literalMiddleAnnulusCore := by
  ext m
  rw [cachedAnnulusCore,literalMiddleAnnulusCore,Finset.mem_filter,Finset.mem_filter]
  simp only [cachedAnnulusKeep,annulusKeep,cachedExteriorWeight_eq]

def cachedSparseExteriorGram (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : LiftRow × TransverseIndex) : GaussianRat :=
  ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels F I.2,
    let a := archivedRotatedCoefficientAt (I.2-n) I.1 t
    let b := archivedRotatedCoefficientAt (J.2-n) J.1 t
    if a = 0 ∨ b = 0 then 0 else QuadraticAlgebra.C ((r.cachedExteriorWeight F n t)⁻¹)*a*star b

theorem cachedSparseExteriorGram_eq (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : LiftRow × TransverseIndex) :
    r.cachedSparseExteriorGram F I J = r.sparseWeightedExteriorGram F I J := by
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro n _
  simp only [archivedRotatedCoefficientAt_eq,cachedExteriorWeight_eq]
  split
  · rename_i hz
    rcases hz with h|h <;> simp [h]
  · rfl

def cachedAnnulusLowerEntry (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : AnnulusCoreIndex F) : GaussianRat :=
  let u : LiftRow × TransverseIndex := (I.1,I.2.val)
  let v : LiftRow × TransverseIndex := (J.1,J.2.val)
  archivedRotatedCoefficientAt (u.2-v.2) u.1 v.1 +
    (if I = J then QuadraticAlgebra.C (r.coreDiagonalCorrection u) else 0) -
    r.cachedSparseExteriorGram F u v

theorem cachedAnnulusLowerEntry_eq (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : AnnulusCoreIndex F) :
    r.cachedAnnulusLowerEntry F I J = r.sparseAnnulusLowerEntry F I J := by
  simp only [cachedAnnulusLowerEntry,sparseAnnulusLowerEntry,cachedSparseExteriorGram_eq,
    archivedRotatedCoefficientAt_eq]

end PeriodicAcoustic.Class65.MiddleWindowRow
