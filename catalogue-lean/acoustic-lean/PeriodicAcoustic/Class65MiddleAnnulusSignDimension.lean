import PeriodicAcoustic.Class65MiddleAnnulusRows

/-! Each transverse mode contributes four positive and four negative
rows to the exterior sign, regardless of its side of the midpoint. -/

namespace PeriodicAcoustic.Class65

open Class63

namespace MiddleWindowRow

def positiveCopy (r : MiddleWindowRow) (m : TransverseIndex) : Bool :=
  decide (r.energySide m = 1)

theorem signature_eq_one_iff_copy (r : MiddleWindowRow) (m : TransverseIndex)
    (i : LiftRow) : r.liftRowSignature m i = 1 ↔ i.1 = r.positiveCopy m := by
  rcases i with ⟨b,k⟩
  by_cases hm : 200*r.kineticNumerator m < r.midpointNumerator
  · cases b <;> simp [liftRowSignature, positiveCopy, energySide, hm]
  · cases b <;> simp [liftRowSignature, positiveCopy, energySide, hm]

def positiveAnnulusRowEquiv (r : MiddleWindowRow) (F : Finset TransverseIndex) :
    {I : LiftRow × F // r.liftRowSignature I.2.val I.1 = 1} ≃ Fin 4 × F where
  toFun I := (I.val.1.2,I.val.2)
  invFun I := ⟨((r.positiveCopy I.2.val,I.1),I.2),
    (r.signature_eq_one_iff_copy I.2.val _).mpr rfl⟩
  left_inv I := by
    apply Subtype.ext
    exact Prod.ext
      (Prod.ext ((r.signature_eq_one_iff_copy I.val.2.val I.val.1).mp I.prop).symm rfl) rfl
  right_inv _ := rfl

theorem positiveAnnulusRows_card (r : MiddleWindowRow) (F : Finset TransverseIndex) :
    Fintype.card {I : LiftRow × F // r.liftRowSignature I.2.val I.1 = 1} = 4*F.card := by
  rw [Fintype.card_congr (r.positiveAnnulusRowEquiv F),Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]

end MiddleWindowRow
end PeriodicAcoustic.Class65
