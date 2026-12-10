import PeriodicAcoustic.Class63Interval208Replay
import PeriodicAcoustic.Class63SparseLiftEnclosure

/-! Exact Class 63 source replay in the verified 208-bit grid and
literal minimum-degree order. -/

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

def literalRoundedEntry208 (i : Fin 7) (upper : Bool) (a b : ℕ) : DyadicComplexRect :=
  if ha : a < (windowRow i).liftSize then
    if hb : b < (windowRow i).liftSize then
      let z := sparseFiniteComparisonEntry (windowRow i) upper
        (liftPivotEnumerate i ⟨a,ha⟩) (liftPivotEnumerate i ⟨b,hb⟩)
      Dyadic208.encloseComplex (z.re,z.im)
    else zeroRect
  else zeroRect

def literalInitial208 (i : Fin 7) (upper : Bool) : LowerTriangle :=
  initializeLowerCandidates (windowRow i).liftSize (sparseLiftColumns i) (literalRoundedEntry208 i upper)

theorem literalInitial208_encloses (i : Fin 7) (upper : Bool) :
    Dyadic208.Encloses208 (windowRow i).liftSize 0 (literalInitial208 i upper)
      (literalReplayEntries i upper (liftPivotEquiv i)) := by
  intro a b _ hba ha
  have hb := lt_of_le_of_lt hba ha
  let x : Fin (windowRow i).liftSize := ⟨a,ha⟩
  let y : Fin (windowRow i).liftSize := ⟨b,hb⟩
  rw [literalInitial208,lookup_initializeLowerCandidates _ _ _ hba ha]
  have hExact : literalReplayEntries i upper (liftPivotEquiv i) a b =
      (sparseFiniteComparisonEntry (windowRow i) upper (liftPivotEnumerate i x) (liftPivotEnumerate i y)).toComplex := by
    simp only [literalReplayEntries,dite_eq_left ha,dite_eq_left hb,sparseFiniteComparisonEntry_eq]
    rfl
  rw [hExact]
  by_cases hCol : b ∈ sparseLiftColumns i a
  · rw [ite_eq_left hCol,literalRoundedEntry208,dite_eq_left ha,dite_eq_left hb]
    simpa only [GaussianRat.toComplex_eq] using
      Dyadic208.rectContains_encloseComplex ((sparseFiniteComparisonEntry (windowRow i) upper (liftPivotEnumerate i x)
        (liftPivotEnumerate i y)).re,(sparseFiniteComparisonEntry (windowRow i) upper (liftPivotEnumerate i x)
        (liftPivotEnumerate i y)).im)
  · have h := not_or.mp (fun h => hCol ((mem_sparseLiftColumns i x y).mpr h))
    have hne : liftPivotEnumerate i x ≠ liftPivotEnumerate i y := by
      intro he
      exact h.1 (congrArg Fin.val ((liftPivotEquiv i).injective he))
    rw [ite_eq_right hCol,sparseFiniteComparisonEntry_eq_zero_of_not_liftUnionEdge _ _ _ _ hne h.2,map_zero]
    exact Dyadic208.rectContains_zeroRect

def literalReplay208 (i : Fin 7) (upper : Bool) : Except ℕ (List DyadicInterval) :=
  Dyadic208.replay208 (windowRow i).liftSize (literalInitial208 i upper)

def literalReplay208_checks (i : Fin 7) (upper : Bool) : Bool :=
  match literalReplay208 i upper with
  | .error _ => false
  | .ok pivots =>
    let pmin := if upper then (windowRow i).plusPivot else (windowRow i).minusPivot
    decide (negativeCount (pivots.map Dyadic208.coarsen) = (windowRow i).negativeCount) &&
      pivots.all (fun p => decide (Dyadic208.separatedAt72 p) &&
        decide (pmin ≤ (absPivotLowerTicks p:ℚ)/(Dyadic208.scale:ℚ)))

theorem literalComparison_inertia_of_replay208 (i : Fin 7) (upper : Bool) (pivots : List DyadicInterval)
    (hReplay : literalReplay208 i upper = .ok pivots)
    (hP : ∀ p ∈ pivots, Dyadic208.separatedAt72 p)
    (hCount : negativeCount (pivots.map Dyadic208.coarsen) = (windowRow i).negativeCount) :
    let hM := finiteComparisonMatrix_isHermitian (windowRow i) upper
    {a | hM.eigenvalues a < 0}.ncard = (windowRow i).negativeCount ∧
      ∀ a, hM.eigenvalues a ≠ 0 := by
  let order := liftPivotEquiv i
  let hM := finiteComparisonMatrix_isHermitian (windowRow i) upper
  have hEntry (a b : Fin (windowRow i).liftSize) : literalReplayEntries i upper order a.val b.val =
      finiteComparisonMatrix (windowRow i) upper (order a) (order b) := by
    simp only [literalReplayEntries,dite_eq_left a.isLt,dite_eq_left b.isLt,Fin.eta]
  obtain ⟨hNeg,hNz⟩ := Dyadic208.replay208_inertia_of_finEntries (hM.submatrix order) hEntry
    (literalInitial208_encloses i upper) hReplay hP
  exact ⟨(hermitian_submatrix_equiv_eigenvalue_count hM order (fun x => x < 0)).symm.trans (hNeg.trans hCount),
    (hermitian_submatrix_equiv_eigenvalues_nonzero hM order).mp hNz⟩

theorem literalComparison_inertia_of_replay208_checks (i : Fin 7) (upper : Bool)
    (h : literalReplay208_checks i upper = true) :
    let hM := finiteComparisonMatrix_isHermitian (windowRow i) upper
    {a | hM.eigenvalues a < 0}.ncard = (windowRow i).negativeCount ∧
      ∀ a, hM.eigenvalues a ≠ 0 := by
  cases hReplay : literalReplay208 i upper with
  | error k => simp [literalReplay208_checks,hReplay] at h
  | ok pivots =>
    simp only [literalReplay208_checks,hReplay,Bool.and_eq_true,decide_eq_true_eq] at h
    refine literalComparison_inertia_of_replay208 i upper pivots hReplay (fun p hp => ?_) h.1
    have hp' := List.all_eq_true.mp h.2 p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hp'
    exact hp'.1

end PeriodicAcoustic.Class63
