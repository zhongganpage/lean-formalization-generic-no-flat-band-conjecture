import PeriodicAcoustic.Class65MiddleAnnulusRows

/-! The row magnitude cap for the exact rotated
stencil dominates every exterior signed row cap. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65

open Class63 Class59

def rotatedLiftRowMass (i : LiftRow) : ℚ :=
  ∑ j : LiftRow, ∑ q ∈ liftFrequencyBox, gaussianCoefficientAbsBound (rotatedLiftPotential q i j)

private theorem zero_mem_liftFrequencyBox : (0 : TransverseIndex) ∈ liftFrequencyBox := by
  decide +kernel

theorem MiddleWindowRow.exteriorRho_le_rotatedLiftRowMass (r : MiddleWindowRow)
    (F : Finset TransverseIndex) (m : TransverseIndex) (i : LiftRow) :
    r.exteriorRho F m i ≤ rotatedLiftRowMass i := by
  let d := -(r.liftRowSignature m i : ℚ)*(rotatedLiftPotential 0 i i).re
  have hMass (j : LiftRow) (q : TransverseIndex) :
      (if i = j ∧ q = 0 then d else 0)+r.sameSignLaurentCap F m q i j ≤
        gaussianCoefficientAbsBound (rotatedLiftPotential q i j) := by
    by_cases hj : i = j
    · subst j
      by_cases hq : q = 0
      · subst q
        have hDiag : d ≤ gaussianCoefficientAbsBound (rotatedLiftPotential 0 i i) := by
          rcases r.liftRowSignature_eq_one_or_neg_one m i with h|h
          · simp only [d,h,Int.cast_one,neg_one_mul,gaussianCoefficientAbsBound]
            exact (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
          · simp only [d,h,Int.cast_neg,Int.cast_one,neg_neg,one_mul,gaussianCoefficientAbsBound]
            exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
        simpa [sameSignLaurentCap] using hDiag
      · simp only [hq,and_false,ite_false,zero_add,sameSignLaurentCap]
        split
        · exact le_rfl
        · unfold gaussianCoefficientAbsBound
          positivity
    · simp only [hj,false_and,ite_false,zero_add,sameSignLaurentCap]
      split
      · exact le_rfl
      · unfold gaussianCoefficientAbsBound
        positivity
  have hDiag :
      (∑ j : LiftRow, ∑ q ∈ liftFrequencyBox, if i = j ∧ q = 0 then d else 0) = d := by
    have hInner (j : LiftRow) :
        (∑ q ∈ liftFrequencyBox, if i = j ∧ q = 0 then d else 0) = if i = j then d else 0 := by
      by_cases hj : i = j
      · simp only [hj,true_and,ite_true,Finset.sum_ite_eq',zero_mem_liftFrequencyBox]
      · simp [hj]
    simp only [hInner,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  calc
    r.exteriorRho F m i =
      ∑ j : LiftRow, ∑ q ∈ liftFrequencyBox,
        ((if i = j ∧ q = 0 then d else 0)+r.sameSignLaurentCap F m q i j) := by
          rw [exteriorRho]
          simp only [Finset.sum_add_distrib,hDiag,d]
    _ ≤ rotatedLiftRowMass i :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => hMass j q

end PeriodicAcoustic.Class65
