import PeriodicAcoustic.Class63ComparisonEnclosure
import PeriodicAcoustic.Class63LiftBoundarySupport

/-! The exact structurally sparse initialization in the source pivot
order, on the verified Class 52 grid of `2⁻⁷²`. -/

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

def sparseLiftColumns (i : Fin 7) (a : ℕ) : List ℕ :=
  if ha : a < (windowRow i).liftSize then
    let row := liftPivotEnumerate i ⟨a,ha⟩
    (((List.finRange (windowRow i).liftSize).filter fun b =>
      decide (a = b.val ∨ liftUnionEdge (windowRow i) row (liftPivotEnumerate i b))).map Fin.val)
  else []

theorem mem_sparseLiftColumns (i : Fin 7) (a b : Fin (windowRow i).liftSize) :
    b.val ∈ sparseLiftColumns i a.val ↔
      a.val = b.val ∨ liftUnionEdge (windowRow i) (liftPivotEnumerate i a) (liftPivotEnumerate i b) := by
  simp only [sparseLiftColumns,dite_eq_left a.isLt,Fin.eta,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨c,hc,hv⟩
    simpa only [Fin.ext hv] using hc
  · intro h
    exact ⟨b,h,rfl⟩

def sparseLiftRoundedEntry (i : Fin 7) (upper : Bool) (a b : ℕ) : DyadicComplexRect :=
  if ha : a < (windowRow i).liftSize then
    if hb : b < (windowRow i).liftSize then
      let z := sparseFiniteComparisonEntry (windowRow i) upper
        (liftPivotEnumerate i ⟨a,ha⟩) (liftPivotEnumerate i ⟨b,hb⟩)
      encloseGaussian (z.re,z.im)
    else zeroRect
  else zeroRect

def sparseLiftInitial (i : Fin 7) (upper : Bool) : LowerTriangle :=
  initializeLowerCandidates (windowRow i).liftSize (sparseLiftColumns i) (sparseLiftRoundedEntry i upper)

theorem sparseLiftInitial_encloses (i : Fin 7) (upper : Bool) :
    Encloses (windowRow i).liftSize 0 (sparseLiftInitial i upper) (literalReplayEntries i upper (liftPivotEquiv i)) := by
  intro a b _ hba ha
  have hb := lt_of_le_of_lt hba ha
  let x : Fin (windowRow i).liftSize := ⟨a,ha⟩
  let y : Fin (windowRow i).liftSize := ⟨b,hb⟩
  rw [sparseLiftInitial,lookup_initializeLowerCandidates _ _ _ hba ha]
  have hExact : literalReplayEntries i upper (liftPivotEquiv i) a b =
      (sparseFiniteComparisonEntry (windowRow i) upper (liftPivotEnumerate i x) (liftPivotEnumerate i y)).toComplex := by
    simp only [literalReplayEntries,dite_eq_left ha,dite_eq_left hb,sparseFiniteComparisonEntry_eq]
    rfl
  rw [hExact]
  by_cases hCol : b ∈ sparseLiftColumns i a
  · rw [ite_eq_left hCol,sparseLiftRoundedEntry,dite_eq_left ha,dite_eq_left hb]
    simpa only [GaussianRat.toComplex_eq] using
      contains_encloseGaussian ((sparseFiniteComparisonEntry (windowRow i) upper (liftPivotEnumerate i x)
        (liftPivotEnumerate i y)).re,(sparseFiniteComparisonEntry (windowRow i) upper (liftPivotEnumerate i x)
        (liftPivotEnumerate i y)).im)
  · have h := not_or.mp (fun h => hCol ((mem_sparseLiftColumns i x y).mpr h))
    have hne : liftPivotEnumerate i x ≠ liftPivotEnumerate i y := by
      intro he
      exact h.1 (congrArg Fin.val ((liftPivotEquiv i).injective he))
    rw [ite_eq_right hCol,sparseFiniteComparisonEntry_eq_zero_of_not_liftUnionEdge _ _ _ _ hne h.2,map_zero]
    have hz : (⟨((0:ℤ):ℝ),((0:ℤ):ℝ)⟩ : ℂ) = 0 := by apply Complex.ext <;> norm_num
    simpa only [zeroRect,hz] using DyadicComplexRect.contains_ofInts 0 0

def sparseLiftReplay (i : Fin 7) (upper : Bool) : Except ℕ (List DyadicInterval) :=
  replay (windowRow i).liftSize (sparseLiftInitial i upper)

theorem sparseLiftReplay_inertia_of_success (i : Fin 7) (upper : Bool) (pivots : List DyadicInterval)
    (hReplay : sparseLiftReplay i upper = .ok pivots)
    (hCount : negativeCount pivots = (windowRow i).negativeCount) :
    let hM := finiteComparisonMatrix_isHermitian (windowRow i) upper
    {a | hM.eigenvalues a < 0}.ncard = (windowRow i).negativeCount ∧
      ∀ a, hM.eigenvalues a ≠ 0 :=
  literalComparison_inertia_of_replay i upper (liftPivotEquiv i) _ pivots
    (sparseLiftInitial_encloses i upper) hReplay hCount

end PeriodicAcoustic.Class63
