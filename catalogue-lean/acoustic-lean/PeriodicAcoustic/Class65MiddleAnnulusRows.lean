import PeriodicAcoustic.Class65MiddleKinetic
import PeriodicAcoustic.Class65MiddleRotatedLift

/-! Exact row quantities of the rotated middle-annulus exterior. Removing
core columns reduces the same-sign off-diagonal row cap. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65

open Class63 Class59

namespace MiddleWindowRow

def liftRowSignature (r : MiddleWindowRow) (m : TransverseIndex) (i : LiftRow) : ℤ :=
  if i.1 then r.energySide m else -r.energySide m

theorem liftRowSignature_eq_one_or_neg_one (r : MiddleWindowRow) (m : TransverseIndex)
    (i : LiftRow) : r.liftRowSignature m i = 1 ∨ r.liftRowSignature m i = -1 := by
  unfold liftRowSignature energySide
  split <;> split <;> norm_num

theorem signedFreeEntry_ge (r : MiddleWindowRow) (m : TransverseIndex) (i : LiftRow)
    {e : ℝ} (he : e ∈ r.energies) :
    (r.detuningNumerator m : ℝ)/12800 ≤
      (r.liftRowSignature m i : ℝ)*(rotatedLiftFreeSign i : ℝ)*(r.kineticEnergy m-e) := by
  rcases i with ⟨b,k⟩
  cases b <;> simpa [liftRowSignature,rotatedLiftFreeSign] using r.detuningNumerator_le_signed_energy m he

/-- An off-diagonal potential coefficient contributes only when both
rotated rows have the same signature and the target is exterior. -/
def sameSignLaurentCap (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m q : TransverseIndex) (i j : LiftRow) : ℚ :=
  if (i ≠ j ∨ q ≠ 0) ∧ m-q ∉ F ∧ r.liftRowSignature m i = r.liftRowSignature (m-q) j then
    gaussianCoefficientAbsBound (rotatedLiftPotential q i j)
  else 0

def exteriorRho (r : MiddleWindowRow) (F : Finset TransverseIndex) (m : TransverseIndex)
    (i : LiftRow) : ℚ :=
  -(r.liftRowSignature m i : ℚ)*(rotatedLiftPotential 0 i i).re+
    ∑ j : LiftRow, ∑ q ∈ liftFrequencyBox, r.sameSignLaurentCap F m q i j

theorem exteriorRho_antitone (r : MiddleWindowRow) {F G : Finset TransverseIndex}
    (hFG : F ⊆ G) (m : TransverseIndex) (i : LiftRow) :
    r.exteriorRho G m i ≤ r.exteriorRho F m i := by
  unfold exteriorRho
  apply add_le_add (le_refl _)
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro q _
  unfold sameSignLaurentCap
  by_cases h :
      (i ≠ j ∨ q ≠ 0) ∧ m-q ∉ G ∧ r.liftRowSignature m i = r.liftRowSignature (m-q) j
  · rw [ite_eq_left h,ite_eq_left ⟨h.1,fun hm => h.2.1 (hFG hm),h.2.2⟩]
  · rw [ite_eq_right h]
    split
    · unfold gaussianCoefficientAbsBound
      positivity
    · exact le_rfl

def exteriorWeight (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m : TransverseIndex) (i : LiftRow) : ℚ :=
  (r.detuningNumerator m : ℚ)/12800-r.exteriorRho F m i

/-- The precise per-mode inclusion predicate used after coarse annulus
enumeration, expressed with the source's rational row quantities. -/
def annulusKeep (r : MiddleWindowRow) (m : TransverseIndex) : Prop :=
  r.detuningNumerator m ≤ 0 ∨
    ∃ i : LiftRow, r.exteriorWeight ∅ m i ≤ (r.pad : ℚ)

theorem pad_lt_exteriorWeight_of_not_annulusKeep (r : MiddleWindowRow)
    (F : Finset TransverseIndex) (m : TransverseIndex) (i : LiftRow)
    (hm : ¬ r.annulusKeep m) : (r.pad : ℚ) < r.exteriorWeight F m i := by
  have hRho := r.exteriorRho_antitone (Finset.empty_subset F) m i
  have hSmall : (r.pad : ℚ) < r.exteriorWeight ∅ m i :=
    lt_of_not_ge (fun h => hm (Or.inr ⟨i,h⟩))
  unfold exteriorWeight at hSmall ⊢
  linarith only [hSmall,hRho]

end MiddleWindowRow
end PeriodicAcoustic.Class65
