import PeriodicAcoustic.Class63LiteralReplay208
import PeriodicAcoustic.Class63LiftCoefficientTable

/-! Reuse the coefficient table and pivot array throughout a literal
replay, with proofs that the executable data are identical. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

private def cachedCommonExteriorLiftTargets (tab : Array GaussianRat) (r : WindowRow)
    (I J : FiniteLiftIndex r) : Finset (TransverseIndex × LiftRow) :=
  ((incidentExteriorLabels (transverseDisk r) I.2).product Finset.univ).filter fun p =>
    coefficientFromTable tab (I.2-p.1) I.1 p.2 ≠ 0 ∧ coefficientFromTable tab (J.2-p.1) J.1 p.2 ≠ 0

private def cachedUnionEdge (tab : Array GaussianRat) (r : WindowRow) (I J : FiniteLiftIndex r) : Prop :=
  I ≠ J ∧ (coefficientFromTable tab (I.2-J.2) I.1 J.1 ≠ 0 ∨
    liftFreeEdge I J ∨ (cachedCommonExteriorLiftTargets tab r I J).Nonempty)

private instance (tab : Array GaussianRat) (r : WindowRow) (I J : FiniteLiftIndex r) :
    Decidable (cachedUnionEdge tab r I J) := by
  unfold cachedUnionEdge
  infer_instance

private theorem cachedUnionEdge_eq (r : WindowRow) (I J : FiniteLiftIndex r) :
    cachedUnionEdge liftCoefficientTable r I J = liftUnionEdge r I J := by
  unfold cachedUnionEdge liftUnionEdge cachedCommonExteriorLiftTargets commonExteriorLiftTargets
  simp_rw [coefficientFromTable_exact]

private def cachedPivotLabels (tab : Array GaussianRat) (r : WindowRow) : List (FiniteLiftIndex r) :=
  SparseFill.order (SparseFill.ofAdjacency (liftSourceLabels r) fun I J => decide (cachedUnionEdge tab r I J))

private theorem cachedPivotLabels_eq (r : WindowRow) : cachedPivotLabels liftCoefficientTable r = liftPivotLabels r := by
  unfold cachedPivotLabels liftPivotLabels
  congr 2
  funext I J
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,cachedUnionEdge_eq]

private def cachedBoundaryGram (tab : Array GaussianRat) (r : WindowRow) (I J : FiniteLiftIndex r) : GaussianRat :=
  ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels (transverseDisk r) I.2,
    coefficientFromTable tab (I.2-n) I.1 t*star (coefficientFromTable tab (J.2-n) J.1 t)

private def cachedComparisonEntry (tab : Array GaussianRat) (r : WindowRow) (upper : Bool)
    (I J : FiniteLiftIndex r) : GaussianRat :=
  coefficientFromTable tab (I.2-J.2) I.1 J.1 +
    (if liftFreeEdge I J then QuadraticAlgebra.C (r.midpoint-transverseEnergyQ r I.2) else 0) +
    QuadraticAlgebra.C (if upper then (1:ℚ) else -1) *
      ((if I = J then QuadraticAlgebra.C r.radius else 0) +
        QuadraticAlgebra.C r.exteriorInverseBound * cachedBoundaryGram tab r I J)

private theorem cachedComparisonEntry_eq (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) :
    cachedComparisonEntry liftCoefficientTable r upper I J = sparseFiniteComparisonEntry r upper I J := by
  have h : liftFreeEdge I J ↔ ((I.2.val:TransverseIndex) = J.2.val ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1) := by
    exact ⟨fun h => ⟨congrArg Subtype.val h.1,h.2⟩,fun h => ⟨Subtype.ext h.1,h.2⟩⟩
  simp only [cachedComparisonEntry,sparseFiniteComparisonEntry,liftedFourierEntry,cachedBoundaryGram,
    sparseBoundaryGramEntry,coefficientFromTable_exact,h]

private def columnsWith (tab : Array GaussianRat) (i : Fin 7)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a : ℕ) : List ℕ :=
  if ha : a < (windowRow i).liftSize then
    let row := label ⟨a,ha⟩
    (((List.finRange (windowRow i).liftSize).filter fun b =>
      decide (a = b.val ∨ cachedUnionEdge tab (windowRow i) row (label b))).map Fin.val)
  else []

private theorem columnsWith_eq (i : Fin 7) (a : ℕ) :
    columnsWith liftCoefficientTable i (liftPivotEnumerate i) a = sparseLiftColumns i a := by
  unfold columnsWith sparseLiftColumns
  by_cases h : a < (windowRow i).liftSize
  · simp only [dite_eq_left h]
    congr 2
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,cachedUnionEdge_eq]
  · simp [h]

private def roundedWith (tab : Array GaussianRat) (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a b : ℕ) : DyadicComplexRect :=
  if ha : a < (windowRow i).liftSize then
    if hb : b < (windowRow i).liftSize then
      let z := cachedComparisonEntry tab (windowRow i) upper (label ⟨a,ha⟩) (label ⟨b,hb⟩)
      Dyadic208.encloseComplex (z.re,z.im)
    else zeroRect
  else zeroRect

private theorem roundedWith_eq (i : Fin 7) (upper : Bool) (a b : ℕ) :
    roundedWith liftCoefficientTable i upper (liftPivotEnumerate i) a b = literalRoundedEntry208 i upper a b := by
  unfold roundedWith literalRoundedEntry208
  by_cases ha : a < (windowRow i).liftSize <;> by_cases hb : b < (windowRow i).liftSize <;>
    simp [ha,hb,cachedComparisonEntry_eq]

private def pivotArray (i : Fin 7) : Array (FiniteLiftIndex (windowRow i)) :=
  (cachedPivotLabels liftCoefficientTable (windowRow i)).toArray

private theorem pivotArray_size (i : Fin 7) : (pivotArray i).size = (windowRow i).liftSize := by
  simpa only [pivotArray,cachedPivotLabels_eq,List.size_toArray] using liftPivotLabels_size i

private def rowAt (i : Fin 7) (rows : Array (FiniteLiftIndex (windowRow i)))
    (hr : rows.size = (windowRow i).liftSize) (a : Fin (windowRow i).liftSize) : FiniteLiftIndex (windowRow i) :=
  rows[a.val]'(hr.symm ▸ a.isLt)

private theorem rowAt_pivotArray (i : Fin 7) : rowAt i (pivotArray i) (pivotArray_size i) = liftPivotEnumerate i := by
  funext a
  simp only [rowAt,pivotArray,cachedPivotLabels_eq,List.getElem_toArray,liftPivotEnumerate,List.get_eq_getElem,Fin.val_cast]

def cachedInitial208 (i : Fin 7) (upper : Bool) : LowerTriangle :=
  let tab := liftCoefficientTable
  let rows := pivotArray i
  let label := rowAt i rows (pivotArray_size i)
  initializeLowerCandidates (windowRow i).liftSize (columnsWith tab i label) (roundedWith tab i upper label)

theorem cachedInitial208_eq (i : Fin 7) (upper : Bool) : cachedInitial208 i upper = literalInitial208 i upper := by
  unfold cachedInitial208 literalInitial208
  dsimp only
  rw [rowAt_pivotArray]
  rw [show columnsWith liftCoefficientTable i (liftPivotEnumerate i) = sparseLiftColumns i from
    funext (columnsWith_eq i)]
  rw [show roundedWith liftCoefficientTable i upper (liftPivotEnumerate i) = literalRoundedEntry208 i upper from
    funext (fun a => funext (roundedWith_eq i upper a))]

def cachedReplay208 (i : Fin 7) (upper : Bool) : Except ℕ (List DyadicInterval) :=
  Dyadic208.replay208 (windowRow i).liftSize (cachedInitial208 i upper)

theorem cachedReplay208_eq (i : Fin 7) (upper : Bool) : cachedReplay208 i upper = literalReplay208 i upper := by
  rw [cachedReplay208,cachedInitial208_eq,literalReplay208]

def cachedReplay208_checks (i : Fin 7) (upper : Bool) : Bool :=
  match cachedReplay208 i upper with
  | .error _ => false
  | .ok pivots =>
    let pmin := if upper then (windowRow i).plusPivot else (windowRow i).minusPivot
    decide (negativeCount (pivots.map Dyadic208.coarsen) = (windowRow i).negativeCount) &&
      pivots.all (fun p => decide (Dyadic208.separatedAt72 p) &&
        decide (pmin ≤ (absPivotLowerTicks p:ℚ)/(Dyadic208.scale:ℚ)))

theorem cachedReplay208_checks_eq (i : Fin 7) (upper : Bool) :
    cachedReplay208_checks i upper = literalReplay208_checks i upper := by
  rw [cachedReplay208_checks,literalReplay208_checks,cachedReplay208_eq]
  rfl

/-- Reuse the same sparse initial rounding with any specified finite
enumeration. Only its correctness as an equivalence enters the theorem. -/
def cachedInitial208ByLabels (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) : LowerTriangle :=
  let tab := liftCoefficientTable
  initializeLowerCandidates (windowRow i).liftSize (columnsWith tab i label) (roundedWith tab i upper label)

/-- The diagonal is always included in the sparse initialization. -/
theorem cachedInitial208ByLabels_lookup_diagonal (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i))
    (a : Fin (windowRow i).liftSize) :
    let z := sparseFiniteComparisonEntry (windowRow i) upper (label a) (label a)
    lookup (cachedInitial208ByLabels i upper label) a.val a.val =
      Dyadic208.encloseComplex (z.re,z.im) := by
  intro z
  have hCol : a.val ∈ columnsWith liftCoefficientTable i label a.val := by
    simp only [columnsWith,dite_eq_left a.isLt,List.mem_map,List.mem_filter,List.mem_finRange,
      true_and,decide_eq_true_eq]
    exact ⟨a,Or.inl rfl,rfl⟩
  rw [cachedInitial208ByLabels,lookup_initializeLowerCandidates _ _ _ le_rfl a.isLt,ite_eq_left hCol]
  simp only [roundedWith,dite_eq_left a.isLt,cachedComparisonEntry_eq,Fin.eta,z]


theorem cachedInitial208ByLabels_encloses (i : Fin 7) (upper : Bool)
    (order : Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i)) :
    Dyadic208.Encloses208 (windowRow i).liftSize 0 (cachedInitial208ByLabels i upper order)
      (literalReplayEntries i upper order) := by
  intro a b _ hba ha
  have hb := lt_of_le_of_lt hba ha
  let x : Fin (windowRow i).liftSize := ⟨a,ha⟩
  let y : Fin (windowRow i).liftSize := ⟨b,hb⟩
  rw [cachedInitial208ByLabels,lookup_initializeLowerCandidates _ _ _ hba ha]
  have hCol : b ∈ columnsWith liftCoefficientTable i order a ↔
      a = b ∨ liftUnionEdge (windowRow i) (order x) (order y) := by
    simp only [columnsWith,dite_eq_left ha,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
      decide_eq_true_eq,cachedUnionEdge_eq]
    constructor
    · rintro ⟨c,hc,hv⟩
      simpa only [show c = y from Fin.ext hv] using hc
    · intro h
      exact ⟨y,h,rfl⟩
  have hExact : literalReplayEntries i upper order a b =
      (sparseFiniteComparisonEntry (windowRow i) upper (order x) (order y)).toComplex := by
    simp only [literalReplayEntries,dite_eq_left ha,dite_eq_left hb,sparseFiniteComparisonEntry_eq]
    rfl
  rw [hExact]
  by_cases hc : b ∈ columnsWith liftCoefficientTable i order a
  · rw [ite_eq_left hc,roundedWith,dite_eq_left ha,dite_eq_left hb,cachedComparisonEntry_eq]
    simpa only [GaussianRat.toComplex_eq] using
      Dyadic208.rectContains_encloseComplex ((sparseFiniteComparisonEntry (windowRow i) upper (order x) (order y)).re,
        (sparseFiniteComparisonEntry (windowRow i) upper (order x) (order y)).im)
  · obtain ⟨hne,hEdge⟩ := not_or.mp (fun h => hc (hCol.mpr h))
    have hne' : order x ≠ order y := fun h => hne (congrArg Fin.val (order.injective h))
    rw [ite_eq_right hc,sparseFiniteComparisonEntry_eq_zero_of_not_liftUnionEdge _ _ _ _ hne' hEdge,map_zero]
    exact Dyadic208.rectContains_zeroRect

end PeriodicAcoustic.Class63
