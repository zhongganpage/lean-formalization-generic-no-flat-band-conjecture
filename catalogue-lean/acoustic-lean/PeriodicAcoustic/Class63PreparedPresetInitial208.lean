import PeriodicAcoustic.Class63HoistedPresetInitial208
import PeriodicAcoustic.Class63PrunedExteriorCoefficients

/-! Store each row's sparse exterior coefficients once. Candidate selection
and exact rounding both read that same row table. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

private abbrev PreparedLiftRow (r : WindowRow) :=
  FiniteLiftIndex r × Finset ((TransverseIndex × LiftRow) × GaussianRat)

private def prepareLiftRow (i : Fin 7) (I : FiniteLiftIndex (windowRow i)) :
    PreparedLiftRow (windowRow i) :=
  (I,prunedExteriorCoeffs liftCoefficientTable (windowRow i) I)

private def preparedEdge (i : Fin 7) (I : PreparedLiftRow (windowRow i))
    (J : FiniteLiftIndex (windowRow i)) : Bool :=
  decide (I.1 ≠ J) &&
    (decide (coefficientFromTable liftCoefficientTable (I.1.2-J.2) I.1.1 J.1 ≠ 0) ||
      decide (liftFreeEdge I.1 J) || prunedExteriorOverlap liftCoefficientTable I.2 J)

private theorem preparedEdge_eq (i : Fin 7) (I J : FiniteLiftIndex (windowRow i)) :
    preparedEdge i (prepareLiftRow i I) J = decide (liftUnionEdge (windowRow i) I J) := by
  change (decide (I ≠ J) &&
    (decide (coefficientFromTable liftCoefficientTable (I.2-J.2) I.1 J.1 ≠ 0) ||
      decide (liftFreeEdge I J) ||
        prunedExteriorOverlap liftCoefficientTable (prunedExteriorCoeffs liftCoefficientTable (windowRow i) I) J)) = _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,prunedExteriorOverlap_eq_true,
    liftUnionEdge,commonExteriorLiftTargets,coefficientFromTable_exact,or_assoc]

private def preparedColumns (i : Fin 7)
    (rows : Fin (windowRow i).liftSize → PreparedLiftRow (windowRow i)) (a : ℕ) : List ℕ :=
  if ha : a < (windowRow i).liftSize then
    let I := rows ⟨a,ha⟩
    (((List.finRange (windowRow i).liftSize).filter fun b =>
      decide (a = b.val) || preparedEdge i I (rows b).1).map Fin.val)
  else []

private def exactComparisonWithGram (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r)
    (gram : GaussianRat) : GaussianRat :=
  coefficientFromTable liftCoefficientTable (I.2-J.2) I.1 J.1 +
    (if liftFreeEdge I J then QuadraticAlgebra.C (r.midpoint-transverseEnergyQ r I.2) else 0) +
    QuadraticAlgebra.C (if upper then (1:ℚ) else -1) *
      ((if I = J then QuadraticAlgebra.C r.radius else 0) +
        QuadraticAlgebra.C r.exteriorInverseBound * gram)

private def preparedRounded (i : Fin 7) (upper : Bool)
    (rows : Fin (windowRow i).liftSize → PreparedLiftRow (windowRow i)) (a b : ℕ) : DyadicComplexRect :=
  if ha : a < (windowRow i).liftSize then
    if hb : b < (windowRow i).liftSize then
      let I := rows ⟨a,ha⟩
      let J := (rows ⟨b,hb⟩).1
      let z := exactComparisonWithGram (windowRow i) upper I.1 J
        (prunedExteriorGram liftCoefficientTable I.2 J)
      Dyadic208.encloseComplex (z.re,z.im)
    else zeroRect
  else zeroRect

private def preparedRowArray (i : Fin 7)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) :
    Array (PreparedLiftRow (windowRow i)) :=
  Array.ofFn fun a => prepareLiftRow i (label a)

private def readPreparedRow (i : Fin 7) (rows : Array (PreparedLiftRow (windowRow i)))
    (hRows : rows.size = (windowRow i).liftSize) (a : Fin (windowRow i).liftSize) :
    PreparedLiftRow (windowRow i) :=
  rows[a.val]'(hRows.symm ▸ a.isLt)

private theorem preparedRowArray_size (i : Fin 7)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) :
    (preparedRowArray i label).size = (windowRow i).liftSize :=
  Array.size_ofFn

def preparedInitial208ByLabels (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) : LowerTriangle :=
  let rows := preparedRowArray i label
  let rowAt := readPreparedRow i rows (preparedRowArray_size i label)
  initializeLowerCandidates (windowRow i).liftSize (preparedColumns i rowAt)
    (preparedRounded i upper rowAt)

theorem preparedInitial208ByLabels_eq_hoisted (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) :
    preparedInitial208ByLabels i upper label = hoistedInitial208ByLabels i upper label := by
  let rowAt := readPreparedRow i (preparedRowArray i label) (preparedRowArray_size i label)
  have readRow (a : Fin (windowRow i).liftSize) : rowAt a = prepareLiftRow i (label a) := by
    simp only [rowAt,readPreparedRow,preparedRowArray,Array.getElem_ofFn,Fin.eta]
  change initializeLowerCandidates (windowRow i).liftSize (preparedColumns i rowAt)
    (preparedRounded i upper rowAt) = _
  rw [hoistedInitial208ByLabels]
  apply congrArg₂ (initializeLowerCandidates (windowRow i).liftSize)
  · funext a
    rw [hoistedColumns_eq_source]
    by_cases ha : a < (windowRow i).liftSize
    · simp only [preparedColumns,dite_eq_left ha,readRow,preparedEdge_eq]
      congr 2
      funext b
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      rfl
    · simp [preparedColumns,ha]
  · funext a b
    change preparedRounded i upper rowAt a b =
      if ha : a < (windowRow i).liftSize then
        if hb : b < (windowRow i).liftSize then
          let I := label ⟨a,ha⟩
          let J := label ⟨b,hb⟩
          let gram := ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels (transverseDisk (windowRow i)) I.2,
            coefficientFromTable liftCoefficientTable (I.2-n) I.1 t *
              star (coefficientFromTable liftCoefficientTable (J.2-n) J.1 t)
          let z := exactComparisonWithGram (windowRow i) upper I J gram
          Dyadic208.encloseComplex (z.re,z.im)
        else zeroRect
      else zeroRect
    by_cases ha : a < (windowRow i).liftSize <;> by_cases hb : b < (windowRow i).liftSize <;>
      simp [preparedRounded,ha,hb,readRow,prepareLiftRow,prunedExteriorGram_eq_sum]

private theorem preparedSourceArray_size (i : Fin 7) :
    (liftSourceLabels (windowRow i)).toArray.size = (windowRow i).liftSize := by
  simpa only [List.size_toArray] using liftSourceLabels_size i

def preparedPresetInitial208 (i : Fin 7) (upper : Bool) : LowerTriangle :=
  let rows := (liftSourceLabels (windowRow i)).toArray
  preparedInitial208ByLabels i upper fun a =>
    let j := presetPivotOrdinal i a
    rows[j.val]'((preparedSourceArray_size i).symm ▸ j.isLt)

theorem preparedPresetInitial208_eq_preset (i : Fin 7) (upper : Bool) :
    preparedPresetInitial208 i upper = presetInitial208 i upper := by
  rw [preparedPresetInitial208,preparedInitial208ByLabels_eq_hoisted,hoistedInitial208ByLabels_eq_cached]
  rfl

theorem preparedPresetInitial208_encloses (i : Fin 7) (upper : Bool) :
    Dyadic208.Encloses208 (windowRow i).liftSize 0 (preparedPresetInitial208 i upper)
      (literalReplayEntries i upper (presetLiftEquiv i)) := by
  rw [preparedPresetInitial208_eq_preset]
  exact presetInitial208_encloses i upper

end PeriodicAcoustic.Class63
