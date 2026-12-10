import PeriodicAcoustic.Class63LiftReplaySoundness
import PeriodicAcoustic.Class52IntervalPanels

/-! Exact dyadic initialization of the source's two comparison matrices
on the verified Class 52 grid of `2⁻⁷²`. -/

open Matrix

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

private def comparisonEnclosure (z : GaussianRat) : DyadicComplexRect :=
  encloseGaussian (z.re,z.im)

private theorem contains_comparisonEnclosure (z : GaussianRat) :
    (comparisonEnclosure z).Contains z.toComplex := by
  simpa only [comparisonEnclosure,GaussianRat.toComplex_eq] using contains_encloseGaussian (z.re,z.im)

/-- The dense literal lower-triangular initialization is valid in any
finite ordering, including the source's sparse minimum-degree order. -/
def literalReplayInitial (i : Fin 7) (upper : Bool)
    (label : Fin (windowRow i).liftSize → FiniteLiftIndex (windowRow i)) : LowerTriangle :=
  initializeLower (windowRow i).liftSize fun a b =>
    if ha : a < (windowRow i).liftSize then
      if hb : b < (windowRow i).liftSize then
        comparisonEnclosure (finiteComparisonEntry (windowRow i) upper (label ⟨a,ha⟩) (label ⟨b,hb⟩))
      else zeroRect
    else zeroRect

theorem literalReplayInitial_encloses (i : Fin 7) (upper : Bool)
    (order : Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i)) :
    Encloses (windowRow i).liftSize 0 (literalReplayInitial i upper order) (literalReplayEntries i upper order) := by
  unfold literalReplayInitial
  apply encloses_initialize
  intro a b hab ha
  have hb : b < (windowRow i).liftSize := lt_of_le_of_lt hab ha
  simp only [literalReplayEntries,dite_eq_left ha,dite_eq_left hb]
  exact contains_comparisonEnclosure _

theorem literalComparison_inertia_of_initialized_replay (i : Fin 7) (upper : Bool)
    (order : Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i)) (pivots : List DyadicInterval)
    (hReplay : replay (windowRow i).liftSize (literalReplayInitial i upper order) = .ok pivots)
    (hCount : negativeCount pivots = (windowRow i).negativeCount) :
    let hM := finiteComparisonMatrix_isHermitian (windowRow i) upper
    {a | hM.eigenvalues a < 0}.ncard = (windowRow i).negativeCount ∧
      ∀ a, hM.eigenvalues a ≠ 0 :=
  literalComparison_inertia_of_replay i upper order _ pivots (literalReplayInitial_encloses i upper order) hReplay hCount

end PeriodicAcoustic.Class63
