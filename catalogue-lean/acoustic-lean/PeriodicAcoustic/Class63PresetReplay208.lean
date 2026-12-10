import PeriodicAcoustic.Class63CachedLiftReplay208
import PeriodicAcoustic.Class63PresetPivotData

/-! Execute the source comparison using an independently checked
precomputed permutation of the literal lift labels. -/

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

private def sourceArray (i : Fin 7) : Array (FiniteLiftIndex (windowRow i)) :=
  (liftSourceLabels (windowRow i)).toArray

private theorem sourceArray_size (i : Fin 7) : (sourceArray i).size = (windowRow i).liftSize := by
  simpa only [sourceArray,List.size_toArray] using liftSourceLabels_size i

private def labelFromSourceArray (i : Fin 7) (a : Array (FiniteLiftIndex (windowRow i)))
    (ha : a.size = (windowRow i).liftSize) (x : Fin (windowRow i).liftSize) : FiniteLiftIndex (windowRow i) :=
  let j := presetPivotOrdinal i x
  a[j.val]'(ha.symm ▸ j.isLt)

private theorem labelFromSourceArray_eq (i : Fin 7) :
    labelFromSourceArray i (sourceArray i) (sourceArray_size i) = presetLiftLabel i := by
  funext x
  simp only [labelFromSourceArray,sourceArray,List.getElem_toArray,presetLiftLabel,liftSourceLabelAt,
    List.get_eq_getElem,Fin.val_cast]

def presetInitial208 (i : Fin 7) (upper : Bool) : LowerTriangle :=
  let a := sourceArray i
  cachedInitial208ByLabels i upper (labelFromSourceArray i a (sourceArray_size i))

theorem presetInitial208_encloses (i : Fin 7) (upper : Bool) :
    Dyadic208.Encloses208 (windowRow i).liftSize 0 (presetInitial208 i upper)
      (literalReplayEntries i upper (presetLiftEquiv i)) := by
  unfold presetInitial208
  dsimp only
  rw [labelFromSourceArray_eq]
  exact cachedInitial208ByLabels_encloses i upper (presetLiftEquiv i)

def presetReplay208 (i : Fin 7) (upper : Bool) : Except ℕ (List DyadicInterval) :=
  Dyadic208.replay208 (windowRow i).liftSize (presetInitial208 i upper)

def presetReplay208_checks (i : Fin 7) (upper : Bool) : Bool :=
  match presetReplay208 i upper with
  | .error _ => false
  | .ok pivots =>
    let pmin := if upper then (windowRow i).plusPivot else (windowRow i).minusPivot
    decide (negativeCount (pivots.map Dyadic208.coarsen) = (windowRow i).negativeCount) &&
      pivots.all (fun p => decide (Dyadic208.separatedAt72 p) &&
        decide (pmin ≤ (absPivotLowerTicks p:ℚ)/(Dyadic208.scale:ℚ)))

theorem presetReplay208_inertia_of_checks (i : Fin 7) (upper : Bool)
    (h : presetReplay208_checks i upper = true) :
    let hM := finiteComparisonMatrix_isHermitian (windowRow i) upper
    {a | hM.eigenvalues a < 0}.ncard = (windowRow i).negativeCount ∧
      ∀ a, hM.eigenvalues a ≠ 0 := by
  cases hReplay : presetReplay208 i upper with
  | error k => simp [presetReplay208_checks,hReplay] at h
  | ok pivots =>
    simp only [presetReplay208_checks,hReplay,Bool.and_eq_true,decide_eq_true_eq] at h
    have hSep (p : DyadicInterval) (hp : p ∈ pivots) : Dyadic208.separatedAt72 p := by
      have hc := List.all_eq_true.mp h.2 p hp
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
      exact hc.1
    let e := presetLiftEquiv i
    let hM := finiteComparisonMatrix_isHermitian (windowRow i) upper
    have hEntry (a b : Fin (windowRow i).liftSize) : literalReplayEntries i upper e a.val b.val =
        finiteComparisonMatrix (windowRow i) upper (e a) (e b) := by
      simp only [literalReplayEntries,dite_eq_left a.isLt,dite_eq_left b.isLt,Fin.eta]
    obtain ⟨hN,hZ⟩ := Dyadic208.replay208_inertia_of_finEntries (hM.submatrix e) hEntry
      (presetInitial208_encloses i upper) hReplay hSep
    exact ⟨(hermitian_submatrix_equiv_eigenvalue_count hM e (fun x => x < 0)).symm.trans (hN.trans h.1),
      (hermitian_submatrix_equiv_eigenvalues_nonzero hM e).mp hZ⟩

end PeriodicAcoustic.Class63
