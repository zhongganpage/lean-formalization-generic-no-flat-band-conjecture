import PeriodicAcoustic.Class65MiddleRotatedCaps

/-! Direct rational evaluation through the checked archive coefficient
table at arbitrary lattice displacements. -/

namespace PeriodicAcoustic.Class65

open Class63 Class59

private def archiveFrequencyX (q : TransverseIndex) : Fin 9 :=
  ⟨(q 0+4).toNat%9,Nat.mod_lt _ (by decide)⟩

private def archiveFrequencyY (q : TransverseIndex) : Fin 5 :=
  ⟨(q 1+2).toNat%5,Nat.mod_lt _ (by decide)⟩

private theorem archiveFrequencyX_apply_label (a : Fin 9) (b : Fin 5) :
    archiveFrequencyX (middleFrequencyLabel a b) = a := by
  apply Fin.ext
  simp [archiveFrequencyX,middleFrequencyLabel,Nat.mod_eq_of_lt a.isLt]

private theorem archiveFrequencyY_apply_label (a : Fin 9) (b : Fin 5) :
    archiveFrequencyY (middleFrequencyLabel a b) = b := by
  apply Fin.ext
  simp [archiveFrequencyY,middleFrequencyLabel,Nat.mod_eq_of_lt b.isLt]

def archivedRotatedCoefficientAt (q : TransverseIndex) (i j : LiftRow) : GaussianRat :=
  if q ∈ liftFrequencyBox then
    archivedRotatedCoefficient i j (archiveFrequencyX q) (archiveFrequencyY q)
  else 0

theorem archivedRotatedCoefficientAt_eq (q : TransverseIndex) (i j : LiftRow) :
    archivedRotatedCoefficientAt q i j = rotatedLiftPotential q i j := by
  unfold archivedRotatedCoefficientAt
  by_cases h : q ∈ liftFrequencyBox
  · rw [ite_eq_left h]
    obtain ⟨a,b,rfl⟩ := exists_middleFrequencyLabel_of_mem q h
    rw [archiveFrequencyX_apply_label,archiveFrequencyY_apply_label,archivedRotatedCoefficient_exact]
  · rw [ite_eq_right h,rotatedLiftPotential_zero_outside q i j h]

end PeriodicAcoustic.Class65
