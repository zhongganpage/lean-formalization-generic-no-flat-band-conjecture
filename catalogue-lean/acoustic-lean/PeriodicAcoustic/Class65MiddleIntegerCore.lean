import PeriodicAcoustic.Class65MiddleIntegerRho
import PeriodicAcoustic.Class65MiddleFirstCore

/-! Exact integer comparison for annulus membership, using the common
denominator to avoid rational normalization in the core search. -/

namespace PeriodicAcoustic.Class65

open Class63 Class59

namespace MiddleWindowRow

def integerAnnulusKeep (r : MiddleWindowRow) (m : TransverseIndex) : Prop :=
  r.detuningNumerator m ≤ 0 ∨ ∃ i : LiftRow,
    (r.detuningNumerator m-(r.pad : ℤ)*12800)*6689280000 ≤
      r.archiveExteriorRhoNumerator ∅ m i*12800

instance (r : MiddleWindowRow) (m : TransverseIndex) : Decidable (r.integerAnnulusKeep m) := by
  unfold integerAnnulusKeep
  infer_instance

theorem integerAnnulusKeep_iff (r : MiddleWindowRow) (m : TransverseIndex) :
    r.integerAnnulusKeep m ↔ r.annulusKeep m := by
  unfold integerAnnulusKeep annulusKeep
  refine or_congr Iff.rfl (exists_congr fun i => ?_)
  rw [exteriorWeight,exteriorRho_eq_archiveNumerator]
  constructor
  · intro h
    have hq : (((r.detuningNumerator m-(r.pad : ℤ)*12800)*6689280000 : ℤ) : ℚ) ≤
        ((r.archiveExteriorRhoNumerator ∅ m i*12800 : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at hq
    linarith only [hq]
  · intro h
    have hq : (((r.detuningNumerator m-(r.pad : ℤ)*12800)*6689280000 : ℤ) : ℚ) ≤
        ((r.archiveExteriorRhoNumerator ∅ m i*12800 : ℤ) : ℚ) := by
      push_cast
      linarith only [h]
    exact_mod_cast hq

def integerAnnulusCore (r : MiddleWindowRow) : Finset TransverseIndex :=
  middleCandidateBox.filter (fun m => r.detuningNumerator m ≤ 37*12800 ∧ r.integerAnnulusKeep m)

theorem integerAnnulusCore_eq (r : MiddleWindowRow) :
    r.integerAnnulusCore = r.literalMiddleAnnulusCore := by
  ext m
  rw [integerAnnulusCore,literalMiddleAnnulusCore,Finset.mem_filter,Finset.mem_filter]
  exact and_congr_right (fun _ => and_congr_right (fun _ => r.integerAnnulusKeep_iff m))

end MiddleWindowRow

open MiddleWindowRow

def firstIntegerAnnulusCore : Finset TransverseIndex :=
  firstAnnulusCandidateBox.filter (fun m =>
    firstMiddleInertiaRow.detuningNumerator m ≤ 37*12800 ∧ firstMiddleInertiaRow.integerAnnulusKeep m)

set_option maxRecDepth 4096 in
theorem firstIntegerAnnulusCore_eq : firstIntegerAnnulusCore = firstMiddleInertiaRow.literalMiddleAnnulusCore := by
  rw [← firstCachedAnnulusCore_eq]
  ext m
  rw [firstIntegerAnnulusCore,firstCachedAnnulusCore,Finset.mem_filter,Finset.mem_filter]
  have hKeep : firstMiddleInertiaRow.cachedAnnulusKeep m ↔ firstMiddleInertiaRow.annulusKeep m := by
    simp only [cachedAnnulusKeep,annulusKeep,cachedExteriorWeight_eq]
  rw [hKeep,firstMiddleInertiaRow.integerAnnulusKeep_iff]

end PeriodicAcoustic.Class65
