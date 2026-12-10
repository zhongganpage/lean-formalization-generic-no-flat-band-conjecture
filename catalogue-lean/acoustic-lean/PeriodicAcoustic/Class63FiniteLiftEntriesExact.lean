import PeriodicAcoustic.Class63FiniteLiteralLift

/-! Matrix entries of the finite lift agree with the source stencil. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class59

def finiteLiftCoordinateVector (S : Finset TransverseIndex)
    (j : LiftRow × {m // m ∈ S}) : FiniteLiftRows S :=
  WithLp.toLp 2 fun k => if k = j then 1 else 0

theorem finiteLiftCoordinateVector_apply (S : Finset TransverseIndex)
    (j k : LiftRow × {m // m ∈ S}) :
    finiteLiftCoordinateVector S j k = if k = j then 1 else 0 := rfl

theorem finiteRowsInsert_liftCoordinateVector (S : Finset TransverseIndex)
    (j : LiftRow × {m // m ∈ S}) :
    finiteRowsInsert S (finiteLiftCoordinateVector S j) = liftFourierBasisVector j.1 j.2.val := by
  apply PiLp.ext
  intro r
  apply lp.ext
  funext m
  change finiteRowsInsertValue S (finiteLiftCoordinateVector S j) r m =
    liftFourierBasisVector j.1 j.2.val r m
  rw [finiteRowsInsertValue_apply,liftFourierBasisVector_apply]
  by_cases h : m ∈ S
  · rw [dite_eq_left h,finiteLiftCoordinateVector_apply]
    have hEq : (r, (⟨m,h⟩ : {m // m ∈ S})) = j ↔ r = j.1 ∧ m = j.2.val := by
      constructor
      · intro he
        have hSecond := congrArg (Prod.snd : LiftRow × {m // m ∈ S} → _) he
        exact ⟨congrArg Prod.fst he,congrArg Subtype.val hSecond⟩
      · rintro ⟨hr,hm⟩
        exact Prod.ext hr (Subtype.ext hm)
    by_cases he : r = j.1 ∧ m = j.2.val
    · simp only [ite_eq_left (hEq.mpr he),ite_eq_left he]
    · simp only [ite_eq_right (fun h' => he (hEq.mp h')),ite_eq_right he]
  · rw [dite_eq_right h]
    have hne : m ≠ j.2.val := fun he => h (he.symm ▸ j.2.property)
    simp [hne]

theorem finiteLiftOperator_basis_entry (S : Finset TransverseIndex) (r : WindowRow)
    (e : ℚ) (a b : LiftRow × {m // m ∈ S}) :
    finiteLiftOperator S r (e : ℝ) (finiteLiftCoordinateVector S b) a =
      (liftedFourierEntry r e (a.1,a.2.val) (b.1,b.2.val)).toComplex := by
  rw [finiteLiftOperator_apply,finiteRowsInsert_liftCoordinateVector,
    finiteLiftCoordinateVector_apply,liftedFourierEntry_eq_matrixEntry,liftFourierBasisVector_apply]
  have hs : (exchangeLiftCopies a.1,a.2) = b ↔
      ((!a.1.1,a.1.2) = b.1 ∧ a.2.val = b.2.val) := by
    constructor
    · intro he
      have hSecond := congrArg (Prod.snd : LiftRow × {m // m ∈ S} → _) he
      exact ⟨congrArg Prod.fst he,congrArg Subtype.val hSecond⟩
    · rintro ⟨hr,hm⟩
      exact Prod.ext hr (Subtype.ext hm)
  change ((↑((e : ℝ)-transverseEnergy r a.2.val) : ℂ) *
    (if (exchangeLiftCopies a.1,a.2) = b then 1 else 0)) +
      liftPotentialOperator (liftFourierBasisVector b.1 b.2.val) a.1 a.2.val =
    liftPotentialOperator (liftFourierBasisVector b.1 b.2.val) a.1 a.2.val +
      ((↑((e : ℝ)-transverseEnergy r a.2.val) : ℂ) *
        (if (!a.1.1,a.1.2) = b.1 ∧ a.2.val = b.2.val then 1 else 0))
  by_cases he : (!a.1.1,a.1.2) = b.1 ∧ a.2.val = b.2.val
  · simp only [ite_eq_left (hs.mpr he),ite_eq_left he,add_comm]
  · simp only [ite_eq_right (fun h' => he (hs.mp h')),ite_eq_right he,add_comm]

end PeriodicAcoustic.Class63
