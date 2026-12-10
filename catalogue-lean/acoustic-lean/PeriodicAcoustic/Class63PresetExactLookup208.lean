import PeriodicAcoustic.Class63HoistedPresetInitial208

/-! The exact initialized rectangle at any lower key, in the checked
preset order. A key omitted by the sparse initializer has source value zero. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

private def exactSourceArray (i : Fin 7) : Array (FiniteLiftIndex (windowRow i)) :=
  (liftSourceLabels (windowRow i)).toArray

private theorem exactSourceArray_size (i : Fin 7) :
    (exactSourceArray i).size = (windowRow i).liftSize := by
  simpa only [exactSourceArray,List.size_toArray] using liftSourceLabels_size i

private def exactSourceArrayLabel (i : Fin 7) :
    Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i) :=
  let rows := exactSourceArray i
  fun a =>
    let j := presetPivotOrdinal i a
    rows[j.val]'((exactSourceArray_size i).symm ▸ j.isLt)

private theorem exactSourceArrayLabel_eq (i : Fin 7) :
    exactSourceArrayLabel i = presetLiftLabel i := by
  funext a
  simp only [exactSourceArrayLabel,exactSourceArray,List.getElem_toArray,presetLiftLabel,
    liftSourceLabelAt,List.get_eq_getElem,Fin.val_cast]

private def exactSourceColumns (i : Fin 7)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a : ℕ) : List ℕ :=
  if ha : a < (windowRow i).liftSize then
    (((List.finRange (windowRow i).liftSize).filter fun b =>
      decide (a = b.val ∨ liftUnionEdge (windowRow i) (label ⟨a,ha⟩) (label b))).map Fin.val)
  else []

private def exactTableEntry (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) : GaussianRat :=
  let tab := liftCoefficientTable
  let gram := ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels (transverseDisk r) I.2,
    coefficientFromTable tab (I.2-n) I.1 t * star (coefficientFromTable tab (J.2-n) J.1 t)
  coefficientFromTable tab (I.2-J.2) I.1 J.1 +
    (if liftFreeEdge I J then QuadraticAlgebra.C (r.midpoint-transverseEnergyQ r I.2) else 0) +
    QuadraticAlgebra.C (if upper then (1:ℚ) else -1) *
      ((if I = J then QuadraticAlgebra.C r.radius else 0) + QuadraticAlgebra.C r.exteriorInverseBound * gram)

private theorem exactTableEntry_eq (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) :
    exactTableEntry r upper I J = sparseFiniteComparisonEntry r upper I J := by
  have h : liftFreeEdge I J ↔
      ((I.2.val : TransverseIndex) = J.2.val ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1) :=
    ⟨fun h => ⟨congrArg Subtype.val h.1,h.2⟩,fun h => ⟨Subtype.ext h.1,h.2⟩⟩
  simp only [exactTableEntry,sparseFiniteComparisonEntry,liftedFourierEntry,sparseBoundaryGramEntry,
    coefficientFromTable_exact,h]

private def exactTableRounded (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a b : ℕ) :
    DyadicComplexRect :=
  if ha : a < (windowRow i).liftSize then
    if hb : b < (windowRow i).liftSize then
      let z := exactTableEntry (windowRow i) upper (label ⟨a,ha⟩) (label ⟨b,hb⟩)
      Dyadic208.encloseComplex (z.re,z.im)
    else zeroRect
  else zeroRect

private theorem mem_exactSourceColumns (i : Fin 7)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i))
    (a b : Fin (windowRow i).liftSize) :
    b.val ∈ exactSourceColumns i label a.val ↔
      a.val = b.val ∨ liftUnionEdge (windowRow i) (label a) (label b) := by
  simp only [exactSourceColumns,dite_eq_left a.isLt,Fin.eta,List.mem_map,List.mem_filter,
    List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨c,hc,hv⟩
    simpa only [show c = b from Fin.ext hv] using hc
  · intro h
    exact ⟨b,h,rfl⟩

theorem presetInitial208_lookup_exact (i : Fin 7) (upper : Bool) (a b : Fin (windowRow i).liftSize)
    (hba : b.val ≤ a.val) :
    lookup (presetInitial208 i upper) a.val b.val =
      let z := sparseFiniteComparisonEntry (windowRow i) upper (presetLiftLabel i a) (presetLiftLabel i b)
      Dyadic208.encloseComplex (z.re,z.im) := by
  rw [← hoistedPresetInitial208_eq_preset]
  let label := exactSourceArrayLabel i
  change lookup (hoistedInitial208ByLabels i upper label) a.val b.val = _
  rw [hoistedInitial208ByLabels,lookup_initializeLowerCandidates _ _ _ hba a.isLt,hoistedColumns_eq_source]
  change (if b.val ∈ exactSourceColumns i label a.val then
    exactTableRounded i upper label a.val b.val else zeroRect) = _
  have hLabel : label = presetLiftLabel i := exactSourceArrayLabel_eq i
  rw [hLabel]
  simp only [exactTableRounded,dite_eq_left a.isLt,dite_eq_left b.isLt,Fin.eta,exactTableEntry_eq]
  by_cases hc : b.val ∈ exactSourceColumns i (presetLiftLabel i) a.val
  · rw [ite_eq_left hc]
  · obtain ⟨hne,hEdge⟩ := not_or.mp (fun h => hc ((mem_exactSourceColumns i (presetLiftLabel i) a b).mpr h))
    have hDistinct : presetLiftLabel i a ≠ presetLiftLabel i b :=
      fun h => hne (congrArg Fin.val ((presetLiftEquiv i).injective h))
    rw [ite_eq_right hc,sparseFiniteComparisonEntry_eq_zero_of_not_liftUnionEdge _ _ _ _ hDistinct hEdge]
    decide +kernel

end PeriodicAcoustic.Class63
