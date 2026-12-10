import PeriodicAcoustic.Class63HoistedPresetInitial208
import PeriodicAcoustic.Class63InitialCache208

/-! Check an externally supplied sparse table against the initialized
208-bit entries in the verified preset pivot order. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay Dyadic208

private def presetCacheSourceArray (i : Fin 7) : Array (FiniteLiftIndex (windowRow i)) :=
  (liftSourceLabels (windowRow i)).toArray

private theorem presetCacheSourceArray_size (i : Fin 7) :
    (presetCacheSourceArray i).size = (windowRow i).liftSize := by
  simpa only [presetCacheSourceArray,List.size_toArray] using liftSourceLabels_size i

private def presetCacheLabel (i : Fin 7) :
    Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i) :=
  let rows := presetCacheSourceArray i
  fun a =>
    let j := presetPivotOrdinal i a
    rows[j.val]'((presetCacheSourceArray_size i).symm ▸ j.isLt)

private def cacheUnionEdge (tab : Array GaussianRat) {r : WindowRow}
    (incident : Finset (TransverseIndex × LiftRow)) (I J : FiniteLiftIndex r) : Prop :=
  I ≠ J ∧ (coefficientFromTable tab (I.2-J.2) I.1 J.1 ≠ 0 ∨
    liftFreeEdge I J ∨ (incident.filter fun p =>
      coefficientFromTable tab (I.2-p.1) I.1 p.2 ≠ 0 ∧
        coefficientFromTable tab (J.2-p.1) J.1 p.2 ≠ 0).Nonempty)

private instance (tab : Array GaussianRat) {r : WindowRow}
    (incident : Finset (TransverseIndex × LiftRow)) (I J : FiniteLiftIndex r) :
    Decidable (cacheUnionEdge tab incident I J) := by
  unfold cacheUnionEdge
  infer_instance

private def presetCacheColumnsWith (tab : Array GaussianRat) (i : Fin 7)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a : ℕ) : List ℕ :=
  if ha : a < (windowRow i).liftSize then
    let row := label ⟨a,ha⟩
    let incident := (incidentExteriorLabels (transverseDisk (windowRow i)) row.2).product Finset.univ
    (((List.finRange (windowRow i).liftSize).filter fun b =>
      decide (a = b.val ∨ cacheUnionEdge tab incident row (label b))).map Fin.val)
  else []

def presetCacheColumns208 (i : Fin 7) (a : ℕ) : List ℕ :=
  presetCacheColumnsWith liftCoefficientTable i (presetCacheLabel i) a

private def presetCacheBoundaryGram (tab : Array GaussianRat) (r : WindowRow)
    (I J : FiniteLiftIndex r) : GaussianRat :=
  ∑ t : LiftRow, ∑ n ∈ incidentExteriorLabels (transverseDisk r) I.2,
    coefficientFromTable tab (I.2-n) I.1 t*star (coefficientFromTable tab (J.2-n) J.1 t)

private def presetCacheComparisonEntry (tab : Array GaussianRat) (r : WindowRow) (upper : Bool)
    (I J : FiniteLiftIndex r) : GaussianRat :=
  coefficientFromTable tab (I.2-J.2) I.1 J.1 +
    (if liftFreeEdge I J then QuadraticAlgebra.C (r.midpoint-transverseEnergyQ r I.2) else 0) +
    QuadraticAlgebra.C (if upper then (1:ℚ) else -1) *
      ((if I = J then QuadraticAlgebra.C r.radius else 0) +
        QuadraticAlgebra.C r.exteriorInverseBound * presetCacheBoundaryGram tab r I J)

private def presetCacheRoundedWith (tab : Array GaussianRat) (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) (a b : ℕ) : DyadicComplexRect :=
  if ha : a < (windowRow i).liftSize then
    if hb : b < (windowRow i).liftSize then
      let z := presetCacheComparisonEntry tab (windowRow i) upper (label ⟨a,ha⟩) (label ⟨b,hb⟩)
      encloseComplex (z.re,z.im)
    else zeroRect
  else zeroRect

def presetCacheRoundedEntry208 (i : Fin 7) (upper : Bool) (a b : ℕ) : DyadicComplexRect :=
  presetCacheRoundedWith liftCoefficientTable i upper (presetCacheLabel i) a b

private theorem hoistedInitial208ByLabels_eq_cacheInputs (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) :
    hoistedInitial208ByLabels i upper label =
      initializeLowerCandidates (windowRow i).liftSize (presetCacheColumnsWith liftCoefficientTable i label)
        (presetCacheRoundedWith liftCoefficientTable i upper label) := by
  rfl

private theorem hoistedPresetInitial208_eq_byLabel (i : Fin 7) (upper : Bool) :
    hoistedPresetInitial208 i upper = hoistedInitial208ByLabels i upper (presetCacheLabel i) := by
  rfl

/-- The rowwise checker uses the exact initialized candidate lists and rectangles. -/
theorem hoistedPresetInitial208_eq_cacheInputs (i : Fin 7) (upper : Bool) :
    hoistedPresetInitial208 i upper =
      initializeLowerCandidates (windowRow i).liftSize (presetCacheColumns208 i)
        (presetCacheRoundedEntry208 i upper) := by
  rw [hoistedPresetInitial208_eq_byLabel,hoistedInitial208ByLabels_eq_cacheInputs]
  rfl

private def restrictToLower (a : ℕ) (columns : List ℕ) : List ℕ :=
  columns.filter fun b => decide (b ≤ a)

def presetCacheLowerColumns208 (i : Fin 7) (a : ℕ) : List ℕ :=
  restrictToLower a (presetCacheColumns208 i a)

private theorem replay208_initializePresetLower_eq (i : Fin 7) (upper : Bool) :
    replay208 (windowRow i).liftSize
        (initializeLowerCandidates (windowRow i).liftSize (presetCacheLowerColumns208 i)
          (presetCacheRoundedEntry208 i upper)) =
      replay208 (windowRow i).liftSize (hoistedPresetInitial208 i upper) := by
  rw [hoistedPresetInitial208_eq_cacheInputs]
  apply replay208_eq_of_initialLookups
  intro a b hba ha
  simp only [lookup_initializeLowerCandidates _ _ _ hba ha,presetCacheLowerColumns208,
    restrictToLower,List.mem_filter,decide_eq_true_eq,hba,and_true]

/-- Compute each lower candidate list once for the sparse support check. -/
def checkPresetInitial208SparseSupport (i : Fin 7) (R : Cached208Entries) : Bool :=
  let label := presetCacheLabel i
  let columns := Array.ofFn fun a : Fin (windowRow i).liftSize =>
    restrictToLower a.val (presetCacheColumnsWith liftCoefficientTable i label a.val)
  checkInitial208SparseSupport (fun a => columns[a]?.getD []) R

theorem checkPresetInitial208SparseSupport_eq (i : Fin 7) (R : Cached208Entries) :
    checkPresetInitial208SparseSupport i R = checkInitial208SparseSupport (presetCacheLowerColumns208 i) R := by
  unfold checkPresetInitial208SparseSupport
  apply congrArg (fun columns => checkInitial208SparseSupport columns R)
  funext a
  by_cases ha : a < (windowRow i).liftSize
  · simp only [Array.getElem?_ofFn,dite_eq_left ha,Option.getD_some,presetCacheLowerColumns208,presetCacheColumns208]
  · simp only [Array.getElem?_ofFn,dite_eq_right ha,Option.getD_none,presetCacheLowerColumns208,
      presetCacheColumns208,presetCacheColumnsWith,restrictToLower,List.filter_nil]

theorem presetReplay208_eq_of_checkInitialCache (i : Fin 7) (upper : Bool)
    (R : Cached208Entries)
    (hSupport : checkPresetInitial208SparseSupport i R = true)
    (hRows : ∀ a < (windowRow i).liftSize,
      checkInitial208Row (presetCacheLowerColumns208 i) (presetCacheRoundedEntry208 i upper) R a = true) :
    replay208 (windowRow i).liftSize (restore208 R) = presetReplay208 i upper := by
  rw [checkPresetInitial208SparseSupport_eq] at hSupport
  rw [replay208_eq_of_checkInitialCache hSupport hRows,replay208_initializePresetLower_eq,
    hoistedPresetInitial208_eq_preset,presetReplay208]

end PeriodicAcoustic.Class63
