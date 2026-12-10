import PeriodicAcoustic.Class63CheckedSourceOrder
import PeriodicAcoustic.Class63PresetExactLookup208
import PeriodicAcoustic.Class63PrunedExteriorCoefficients

/-! A fixed pivot column can be checked by preparing the pivot label's
exterior coefficients once and evaluating its conjugate row. -/

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

private theorem gaussianRat_eq_of_toComplex_eq {a b : GaussianRat}
    (h : a.toComplex = b.toComplex) : a = b := by
  apply QuadraticAlgebra.ext
  · have hr : (a.re : ℝ) = (b.re : ℝ) := by
      simpa only [GaussianRat.toComplex_eq] using congrArg Complex.re h
    exact_mod_cast hr
  · have hi : (a.im : ℝ) = (b.im : ℝ) := by
      simpa only [GaussianRat.toComplex_eq] using congrArg Complex.im h
    exact_mod_cast hi

private theorem star_sparseFiniteComparisonEntry (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) :
    star (sparseFiniteComparisonEntry r upper I J) = sparseFiniteComparisonEntry r upper J I := by
  apply gaussianRat_eq_of_toComplex_eq
  rw [GaussianRat.toComplex_star,sparseFiniteComparisonEntry_eq,sparseFiniteComparisonEntry_eq]
  exact (finiteComparisonMatrix_isHermitian r upper).apply J I

private def fixedLiftRowValue (r : WindowRow) (upper : Bool) (I : FiniteLiftIndex r) :
    FiniteLiftIndex r → GaussianRat :=
  let tab := liftCoefficientTable
  let exterior := prunedExteriorCoeffs tab r I
  fun J =>
    coefficientFromTable tab (I.2-J.2) I.1 J.1 +
      (if liftFreeEdge I J then QuadraticAlgebra.C (r.midpoint-transverseEnergyQ r I.2) else 0) +
      QuadraticAlgebra.C (if upper then (1 : ℚ) else -1) *
        ((if I = J then QuadraticAlgebra.C r.radius else 0) +
          QuadraticAlgebra.C r.exteriorInverseBound * prunedExteriorGram tab exterior J)

private theorem fixedLiftRowValue_eq (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) :
    fixedLiftRowValue r upper I J = sparseFiniteComparisonEntry r upper I J := by
  have h : liftFreeEdge I J ↔
      ((I.2.val : TransverseIndex) = J.2.val ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1) :=
    ⟨fun h => ⟨congrArg Subtype.val h.1,h.2⟩,fun h => ⟨Subtype.ext h.1,h.2⟩⟩
  simp only [fixedLiftRowValue,prunedExteriorGram_eq_sum,sparseFiniteComparisonEntry,
    liftedFourierEntry,sparseBoundaryGramEntry,coefficientFromTable_exact,h]

def fixedLiftColumn208 (r : WindowRow) (upper : Bool) (I : FiniteLiftIndex r) :
    FiniteLiftIndex r → DyadicComplexRect :=
  let row := fixedLiftRowValue r upper I
  fun J =>
    let z := star (row J)
    Dyadic208.encloseComplex (z.re,z.im)

theorem fixedLiftColumn208_eq (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) :
    fixedLiftColumn208 r upper I J =
      let z := sparseFiniteComparisonEntry r upper J I
      Dyadic208.encloseComplex (z.re,z.im) := by
  unfold fixedLiftColumn208
  dsimp only
  rw [fixedLiftRowValue_eq,star_sparseFiniteComparisonEntry]

def checkPresetPivotColumnOn208 (i : Fin 7) (upper : Bool) (labels : List (FiniteLiftIndex (windowRow i)))
    (pivot : Fin (windowRow i).liftSize) (rows : List (Fin (windowRow i).liftSize))
    (recorded : ℕ → DyadicComplexRect) : Bool :=
  let table := labels.toArray
  let getLabel := fun a => table[(presetPivotOrdinal i a).val]?
  match getLabel pivot with
  | none => false
  | some pivotLabel =>
    let col := fixedLiftColumn208 (windowRow i) upper pivotLabel
    rows.all fun a =>
      if pivot.val ≤ a.val then
        match getLabel a with
        | none => false
        | some rowLabel => decide (recorded a.val = col rowLabel)
      else true

def checkPresetPivotColumn208 (i : Fin 7) (upper : Bool) (labels : List (FiniteLiftIndex (windowRow i)))
    (pivot : Fin (windowRow i).liftSize) (recorded : ℕ → DyadicComplexRect) : Bool :=
  checkPresetPivotColumnOn208 i upper labels pivot (List.finRange (windowRow i).liftSize) recorded

theorem presetLookup_eq_of_checkPivotColumnOn208 (i : Fin 7) (upper : Bool)
    {labels : List (FiniteLiftIndex (windowRow i))} {recorded : ℕ → DyadicComplexRect}
    {pivot : Fin (windowRow i).liftSize} {rows : List (Fin (windowRow i).liftSize)}
    (hLabels : checkLiftSourceLabels i labels = true)
    (hColumn : checkPresetPivotColumnOn208 i upper labels pivot rows recorded = true)
    (a : Fin (windowRow i).liftSize) (hRow : a ∈ rows) (hpa : pivot.val ≤ a.val) :
    lookup (presetInitial208 i upper) a.val pivot.val = recorded a.val := by
  have hGet (a : Fin (windowRow i).liftSize) :
      labels.toArray[(presetPivotOrdinal i a).val]? = some (presetLiftLabel i a) := by
    simpa using checkedSourceLabels_presetLookup i hLabels a
  unfold checkPresetPivotColumnOn208 at hColumn
  simp only [hGet] at hColumn
  have hEntry := List.all_eq_true.mp hColumn a hRow
  simp only [ite_eq_left hpa,decide_eq_true_eq] at hEntry
  rw [presetInitial208_lookup_exact i upper a pivot hpa,← fixedLiftColumn208_eq]
  exact hEntry.symm

theorem presetLookup_eq_of_checkPivotColumn208 (i : Fin 7) (upper : Bool)
    {labels : List (FiniteLiftIndex (windowRow i))} {recorded : ℕ → DyadicComplexRect}
    {pivot : Fin (windowRow i).liftSize}
    (hLabels : checkLiftSourceLabels i labels = true)
    (hColumn : checkPresetPivotColumn208 i upper labels pivot recorded = true)
    (a : Fin (windowRow i).liftSize) (hpa : pivot.val ≤ a.val) :
    lookup (presetInitial208 i upper) a.val pivot.val = recorded a.val :=
  presetLookup_eq_of_checkPivotColumnOn208 i upper hLabels hColumn a (List.mem_finRange _) hpa

end PeriodicAcoustic.Class63
