import PeriodicAcoustic.Class63BoundaryGramSparse
import PeriodicAcoustic.Class54SparseFill
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort

/-! Exact source ordering and structural union graph for the literal
eight-row comparisons. -/

namespace PeriodicAcoustic.Class63

def liftCopyIndex (r : LiftRow) : ℕ := (if r.1 then 4 else 0)+r.2.val

theorem liftCopyIndex_injective : Function.Injective liftCopyIndex := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hi := i.isLt
  have hj := j.isLt
  cases a <;> cases b <;> simp [liftCopyIndex] at h ⊢ <;> omega

private abbrev LiftPivotKey := ℚ ×ₗ (ℕ ×ₗ (ℤ ×ₗ ℤ))

private def liftPivotKey (r : WindowRow) (I : FiniteLiftIndex r) : LiftPivotKey :=
  toLex (-transverseEnergyQ r I.2,toLex (liftCopyIndex I.1,toLex (I.2.val 0,I.2.val 1)))

private theorem liftPivotKey_injective (r : WindowRow) : Function.Injective (liftPivotKey r) := by
  intro I J h
  have h₁ := congrArg (fun p : LiftPivotKey => (ofLex (ofLex p).2).1) h
  have h₂ := congrArg (fun p : LiftPivotKey => (ofLex (ofLex (ofLex p).2).2).1) h
  have h₃ := congrArg (fun p : LiftPivotKey => (ofLex (ofLex (ofLex p).2).2).2) h
  apply Prod.ext
  · exact liftCopyIndex_injective h₁
  · apply Subtype.ext
    funext d
    fin_cases d <;> assumption

def liftPivotLE (r : WindowRow) (I J : FiniteLiftIndex r) : Prop := liftPivotKey r I ≤ liftPivotKey r J

instance (r : WindowRow) : DecidableRel (liftPivotLE r) := fun I J =>
  inferInstanceAs (Decidable (liftPivotKey r I ≤ liftPivotKey r J))

instance (r : WindowRow) : IsTrans (FiniteLiftIndex r) (liftPivotLE r) where
  trans _ _ _ := le_trans

instance (r : WindowRow) : Std.Antisymm (liftPivotLE r) where
  antisymm _ _ h₁ h₂ := liftPivotKey_injective r (le_antisymm h₁ h₂)

instance (r : WindowRow) : Std.Total (liftPivotLE r) where
  total I J := le_total (liftPivotKey r I) (liftPivotKey r J)

theorem liftPivotLE_iff (r : WindowRow) (I J : FiniteLiftIndex r) : liftPivotLE r I J ↔
    transverseEnergyQ r J.2 < transverseEnergyQ r I.2 ∨
      transverseEnergyQ r I.2 = transverseEnergyQ r J.2 ∧
        (liftCopyIndex I.1 < liftCopyIndex J.1 ∨ liftCopyIndex I.1 = liftCopyIndex J.1 ∧
          (I.2.val 0 < J.2.val 0 ∨ I.2.val 0 = J.2.val 0 ∧ I.2.val 1 ≤ J.2.val 1)) := by
  simp only [liftPivotLE,liftPivotKey,Prod.Lex.toLex_le_toLex,neg_lt_neg_iff,neg_inj]

/-- The source order. Decrease the exact transverse detuning diagonal,
then sort by copy and axial row, then the two transverse coordinates. -/
def liftSourceLabels (r : WindowRow) : List (FiniteLiftIndex r) := Finset.univ.sort (liftPivotLE r)

theorem liftSourceLabels_nodup (r : WindowRow) : (liftSourceLabels r).Nodup := Finset.sort_nodup _ _

theorem mem_liftSourceLabels (r : WindowRow) (I : FiniteLiftIndex r) : I ∈ liftSourceLabels r := by
  simp [liftSourceLabels]

theorem liftSourceLabels_size (i : Fin 7) : (liftSourceLabels (windowRow i)).length = (windowRow i).liftSize := by
  rw [liftSourceLabels,Finset.length_sort,Finset.card_univ,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
  exact transverseDisk_liftSize i

def liftFreeEdge {r : WindowRow} (I J : FiniteLiftIndex r) : Prop :=
  I.2 = J.2 ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1

instance {r : WindowRow} (I J : FiniteLiftIndex r) : Decidable (liftFreeEdge I J) := by
  unfold liftFreeEdge
  infer_instance

def commonExteriorLiftTargets (r : WindowRow) (I J : FiniteLiftIndex r) :
    Finset (TransverseIndex × LiftRow) :=
  ((incidentExteriorLabels (transverseDisk r) I.2).product Finset.univ).filter fun p =>
    liftedPotentialCoefficient (I.2-p.1) I.1 p.2 ≠ 0 ∧ liftedPotentialCoefficient (J.2-p.1) J.1 p.2 ≠ 0

def liftUnionEdge (r : WindowRow) (I J : FiniteLiftIndex r) : Prop :=
  I ≠ J ∧ (liftedPotentialCoefficient (I.2-J.2) I.1 J.1 ≠ 0 ∨
    liftFreeEdge I J ∨ (commonExteriorLiftTargets r I J).Nonempty)

instance (r : WindowRow) (I J : FiniteLiftIndex r) : Decidable (liftUnionEdge r I J) := by
  unfold liftUnionEdge
  infer_instance

/-- The minimum-current-degree pivot order with stable ties and clique fill. -/
def liftPivotLabels (r : WindowRow) : List (FiniteLiftIndex r) :=
  SparseFill.order (SparseFill.ofAdjacency (liftSourceLabels r) fun I J => decide (liftUnionEdge r I J))

theorem liftPivotLabels_perm (r : WindowRow) : (liftPivotLabels r).Perm (liftSourceLabels r) :=
  SparseFill.order_ofAdjacency_perm _ _ (liftSourceLabels_nodup r)

theorem liftPivotLabels_nodup (r : WindowRow) : (liftPivotLabels r).Nodup :=
  (liftPivotLabels_perm r).nodup_iff.mpr (liftSourceLabels_nodup r)

theorem liftPivotLabels_size (i : Fin 7) : (liftPivotLabels (windowRow i)).length = (windowRow i).liftSize :=
  (liftPivotLabels_perm (windowRow i)).length_eq.trans (liftSourceLabels_size i)

def liftPivotEnumerate (i : Fin 7) (a : Fin (windowRow i).liftSize) : FiniteLiftIndex (windowRow i) :=
  (liftPivotLabels (windowRow i)).get (a.cast (liftPivotLabels_size i).symm)

noncomputable def liftPivotEquiv (i : Fin 7) : Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i) :=
  Equiv.ofBijective (liftPivotEnumerate i) ⟨fun a b h => by
    have he := (liftPivotLabels_nodup (windowRow i)).injective_get h
    exact Fin.ext (congrArg (fun j : Fin (liftPivotLabels (windowRow i)).length => j.val) he), fun I => by
    have h := (liftPivotLabels_perm (windowRow i)).mem_iff.mpr (mem_liftSourceLabels (windowRow i) I)
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp h
    refine ⟨a.cast (liftPivotLabels_size i),?_⟩
    simpa only [liftPivotEnumerate,Fin.cast_cast,Fin.cast_eq_self] using ha⟩

end PeriodicAcoustic.Class63
