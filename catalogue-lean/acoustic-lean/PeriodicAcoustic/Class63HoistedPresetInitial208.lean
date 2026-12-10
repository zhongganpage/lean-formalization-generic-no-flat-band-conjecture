import PeriodicAcoustic.Class63PresetReplay208

/-! Hoist the exterior incidences shared by all candidate tests in a row.
The initializer returns the existing table for the same source labels. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

private def hoistedUnionEdge (tab : Array GaussianRat) {r : WindowRow}
    (incident : Finset (TransverseIndex × LiftRow)) (I J : FiniteLiftIndex r) : Prop :=
  I ≠ J ∧ (coefficientFromTable tab (I.2-J.2) I.1 J.1 ≠ 0 ∨
    liftFreeEdge I J ∨ (incident.filter fun p =>
      coefficientFromTable tab (I.2-p.1) I.1 p.2 ≠ 0 ∧
        coefficientFromTable tab (J.2-p.1) J.1 p.2 ≠ 0).Nonempty)

private instance (tab : Array GaussianRat) {r : WindowRow}
    (incident : Finset (TransverseIndex × LiftRow)) (I J : FiniteLiftIndex r) :
    Decidable (hoistedUnionEdge tab incident I J) := by
  unfold hoistedUnionEdge
  infer_instance

private theorem hoistedUnionEdge_eq (r : WindowRow) (I J : FiniteLiftIndex r) :
    hoistedUnionEdge liftCoefficientTable
        ((incidentExteriorLabels (transverseDisk r) I.2).product Finset.univ) I J =
      liftUnionEdge r I J := by
  unfold hoistedUnionEdge liftUnionEdge commonExteriorLiftTargets
  simp_rw [coefficientFromTable_exact]

private def hoistedColumns (tab : Array GaussianRat) (i : Fin 7)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a : ℕ) : List ℕ :=
  if ha : a < (windowRow i).liftSize then
    let row := label ⟨a,ha⟩
    let incident := (incidentExteriorLabels (transverseDisk (windowRow i)) row.2).product Finset.univ
    (((List.finRange (windowRow i).liftSize).filter fun b =>
      decide (a = b.val ∨ hoistedUnionEdge tab incident row (label b))).map Fin.val)
  else []

/-- The hoisted scan visits the same candidate columns in the same order. -/
theorem hoistedColumns_eq_source (i : Fin 7)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a : ℕ) :
    hoistedColumns liftCoefficientTable i label a =
      if ha : a < (windowRow i).liftSize then
        (((List.finRange (windowRow i).liftSize).filter fun b =>
          decide (a = b.val ∨
            liftUnionEdge (windowRow i) (label ⟨a,ha⟩) (label b))).map Fin.val)
      else [] := by
  by_cases ha : a < (windowRow i).liftSize
  · simp only [hoistedColumns,dite_eq_left ha]
    congr 2
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,hoistedUnionEdge_eq]
  · simp [hoistedColumns,ha]

private def hoistedBoundaryGram (tab : Array GaussianRat) (r : WindowRow)
    (I J : FiniteLiftIndex r) : GaussianRat :=
  ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels (transverseDisk r) I.2,
    coefficientFromTable tab (I.2-n) I.1 t*star (coefficientFromTable tab (J.2-n) J.1 t)

private def hoistedComparisonEntry (tab : Array GaussianRat) (r : WindowRow) (upper : Bool)
    (I J : FiniteLiftIndex r) : GaussianRat :=
  coefficientFromTable tab (I.2-J.2) I.1 J.1 +
    (if liftFreeEdge I J then QuadraticAlgebra.C (r.midpoint-transverseEnergyQ r I.2) else 0) +
    QuadraticAlgebra.C (if upper then (1:ℚ) else -1) *
      ((if I = J then QuadraticAlgebra.C r.radius else 0) +
        QuadraticAlgebra.C r.exteriorInverseBound * hoistedBoundaryGram tab r I J)

private def hoistedRounded (tab : Array GaussianRat) (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a b : ℕ) : DyadicComplexRect :=
  if ha : a < (windowRow i).liftSize then
    if hb : b < (windowRow i).liftSize then
      let z := hoistedComparisonEntry tab (windowRow i) upper (label ⟨a,ha⟩) (label ⟨b,hb⟩)
      Dyadic208.encloseComplex (z.re,z.im)
    else zeroRect
  else zeroRect

def hoistedInitial208ByLabels (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) : LowerTriangle :=
  let tab := liftCoefficientTable
  initializeLowerCandidates (windowRow i).liftSize (hoistedColumns tab i label)
    (hoistedRounded tab i upper label)

theorem hoistedInitial208ByLabels_eq_cached (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) :
    hoistedInitial208ByLabels i upper label = cachedInitial208ByLabels i upper label := by
  rfl

theorem hoistedInitial208ByLabels_encloses (i : Fin 7) (upper : Bool)
    (order : Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i)) :
    Dyadic208.Encloses208 (windowRow i).liftSize 0 (hoistedInitial208ByLabels i upper order)
      (literalReplayEntries i upper order) := by
  rw [hoistedInitial208ByLabels_eq_cached]
  exact cachedInitial208ByLabels_encloses i upper order

private def hoistedSourceArray (i : Fin 7) : Array (FiniteLiftIndex (windowRow i)) :=
  (liftSourceLabels (windowRow i)).toArray

private theorem hoistedSourceArray_size (i : Fin 7) :
    (hoistedSourceArray i).size = (windowRow i).liftSize := by
  simpa only [hoistedSourceArray,List.size_toArray] using liftSourceLabels_size i

def hoistedPresetInitial208 (i : Fin 7) (upper : Bool) : LowerTriangle :=
  let rows := hoistedSourceArray i
  hoistedInitial208ByLabels i upper fun a =>
    let j := presetPivotOrdinal i a
    rows[j.val]'((hoistedSourceArray_size i).symm ▸ j.isLt)

theorem hoistedPresetInitial208_eq_preset (i : Fin 7) (upper : Bool) :
    hoistedPresetInitial208 i upper = presetInitial208 i upper := by
  rw [hoistedPresetInitial208,hoistedInitial208ByLabels_eq_cached]
  rfl

theorem hoistedPresetInitial208_encloses (i : Fin 7) (upper : Bool) :
    Dyadic208.Encloses208 (windowRow i).liftSize 0 (hoistedPresetInitial208 i upper)
      (literalReplayEntries i upper (presetLiftEquiv i)) := by
  rw [hoistedPresetInitial208_eq_preset]
  exact presetInitial208_encloses i upper

end PeriodicAcoustic.Class63
