import PeriodicAcoustic.Class47AnalyticMassBranch

/-! Closed range and symmetry descend to the invariant space of a
bounded projection, with a holomorphic compressed family. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class47

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def projectionRange (R : H →L[ℂ] H) : Submodule ℂ H :=
  (1-R).ker

theorem mem_projectionRange_iff (R : H →L[ℂ] H) (x : H) :
    x ∈ projectionRange R ↔ R x = x := by
  change x-R x = 0 ↔ R x = x
  rw [sub_eq_zero,eq_comm]

instance projectionRangeComplete [CompleteSpace H] (R : H →L[ℂ] H) : CompleteSpace (projectionRange R) :=
  (1-R).isClosed_ker.completeSpace_coe

def projectionOntoRange (R : H →L[ℂ] H) (hR : ∀ x, R (R x) = R x) :
    H →L[ℂ] projectionRange R :=
  R.codRestrict (projectionRange R) (fun x => (mem_projectionRange_iff R _).mpr (hR x))

def projectionCompression (R : H →L[ℂ] H) (hR : ∀ x, R (R x) = R x) (P : H →L[ℂ] H) :
    projectionRange R →L[ℂ] projectionRange R :=
  (projectionOntoRange R hR).comp (P.comp (projectionRange R).subtypeL)

theorem projectionCompression_apply_of_commutes
    (R : H →L[ℂ] H) (hR : ∀ x, R (R x) = R x) (P : H →L[ℂ] H)
    (hComm : ∀ x, R (P x) = P (R x)) (x : projectionRange R) :
    (projectionCompression R hR P x : H) = P (x : H) := by
  change R (P (x : H)) = P (x : H)
  rw [hComm,(mem_projectionRange_iff R x).mp x.property]

theorem analyticAt_projectionCompression
    (R : H →L[ℂ] H) (hR : ∀ x, R (R x) = R x) {P : ℂ → H →L[ℂ] H} {s : ℂ}
    (hP : AnalyticAt ℂ P s) :
    AnalyticAt ℂ (fun z => projectionCompression R hR (P z)) s :=
  Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex hP analyticAt_const)

theorem projectionCompression_symmetric
    (R : H →L[ℂ] H) (hR : ∀ x, R (R x) = R x) (P : H →L[ℂ] H)
    (hComm : ∀ x, R (P x) = P (R x)) (hSym : P.toLinearMap.IsSymmetric) :
    (projectionCompression R hR P).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℂ (projectionCompression R hR P x : H) (y : H) =
    inner ℂ (x : H) (projectionCompression R hR P y : H)
  rw [projectionCompression_apply_of_commutes R hR P hComm,
    projectionCompression_apply_of_commutes R hR P hComm]
  exact hSym (x : H) (y : H)

theorem projectionCompression_closed_range
    (R : H →L[ℂ] H) (hR : ∀ x, R (R x) = R x) (P : H →L[ℂ] H)
    (hComm : ∀ x, R (P x) = P (R x)) (hClosed : IsClosed (P.range : Set H)) :
    IsClosed ((projectionCompression R hR P).range : Set (projectionRange R)) := by
  have hEq : ((projectionCompression R hR P).range : Set (projectionRange R)) =
      Subtype.val ⁻¹' (P.range : Set H) := by
    ext y
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(x : H), (projectionCompression_apply_of_commutes R hR P hComm x).symm.trans
        (congrArg Subtype.val hx)⟩
    · rintro ⟨x,hx⟩
      refine ⟨projectionOntoRange R hR x, Subtype.ext ?_⟩
      change (projectionCompression R hR P (projectionOntoRange R hR x) : H) = y
      calc
        _ = P (R x) := projectionCompression_apply_of_commutes R hR P hComm _
        _ = y := by rw [← hComm,show P x = y from hx,
          (mem_projectionRange_iff R y).mp y.property]
  rw [hEq]
  exact hClosed.preimage continuous_subtype_val

end PeriodicAcoustic.Class47
