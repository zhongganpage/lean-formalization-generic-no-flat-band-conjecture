import PeriodicAcoustic.Class63PresetReplay208

/-! Check an externally enumerated source list once. Strict adjacent order
and the exact list length determine the literal source enumeration. -/

namespace PeriodicAcoustic.Class63

private def liftPivotStrict (r : WindowRow) (I J : FiniteLiftIndex r) : Prop :=
  liftPivotLE r I J ∧ I ≠ J

private instance (r : WindowRow) : DecidableRel (liftPivotStrict r) := by
  intro I J
  unfold liftPivotStrict
  infer_instance

private instance (r : WindowRow) : Trans (liftPivotStrict r) (liftPivotStrict r) (liftPivotStrict r) where
  trans := by
    intro I J K hIJ hJK
    refine ⟨IsTrans.trans I J K hIJ.1 hJK.1,?_⟩
    intro hIK
    subst K
    exact hIJ.2 (Std.Antisymm.antisymm I J hIJ.1 hJK.1)

def checkLiftSourceLabels (i : Fin 7) (labels : List (FiniteLiftIndex (windowRow i))) : Bool :=
  decide (labels.length = (windowRow i).liftSize ∧ labels.IsChain (liftPivotStrict (windowRow i)))

theorem eq_liftSourceLabels_of_check (i : Fin 7) {labels : List (FiniteLiftIndex (windowRow i))}
    (h : checkLiftSourceLabels i labels = true) :
    labels = liftSourceLabels (windowRow i) := by
  unfold checkLiftSourceLabels at h
  obtain ⟨hLen,hChain⟩ := of_decide_eq_true h
  have hStrict := List.isChain_iff_pairwise.mp hChain
  have hDistinct : labels.Nodup := hStrict.imp fun h => h.2
  have hSubset : labels ⊆ liftSourceLabels (windowRow i) := by
    intro I _
    exact mem_liftSourceLabels (windowRow i) I
  have hPerm := (hDistinct.subperm hSubset).perm_of_length_le (by
    rw [liftSourceLabels_size i,hLen])
  exact List.Perm.eq_of_pairwise' (r := liftPivotLE (windowRow i)) (hStrict.imp fun h => h.1)
    (Finset.pairwise_sort _ _) hPerm

/-- Discard invalid raw labels before checking the exact enumeration. -/
def readLiftSourceLabels (i : Fin 7) (rows : List (LiftRow × TransverseIndex)) :
    List (FiniteLiftIndex (windowRow i)) :=
  rows.filterMap fun p =>
    if hm : p.2 ∈ transverseDisk (windowRow i) then some (p.1,⟨p.2,hm⟩) else none

theorem checkedSourceLabels_presetLookup (i : Fin 7)
    {labels : List (FiniteLiftIndex (windowRow i))} (h : checkLiftSourceLabels i labels = true)
    (a : Fin (windowRow i).liftSize) :
    labels[(presetPivotOrdinal i a).val]? = some (presetLiftLabel i a) := by
  rw [eq_liftSourceLabels_of_check i h]
  have hBound : (presetPivotOrdinal i a).val < (liftSourceLabels (windowRow i)).length := by
    rw [liftSourceLabels_size i]
    exact (presetPivotOrdinal i a).isLt
  rw [List.getElem?_eq_getElem hBound]
  rfl

end PeriodicAcoustic.Class63
