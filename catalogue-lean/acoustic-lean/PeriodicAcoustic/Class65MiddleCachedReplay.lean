import PeriodicAcoustic.Class65MiddleAnnulusReplayBridge
import PeriodicAcoustic.Class65MiddleCachedAnnulus

/-! A sparse initialization can use the checked table and skip zero
exterior products before evaluating their weights. -/

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59 PeriodicAcoustic.Class52
  PeriodicAcoustic.Class52.IntervalReplay

def cachedAnnulusRoundedEntry208 (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n → AnnulusCoreIndex F) (a b : ℕ) : DyadicComplexRect :=
  if ha : a < n then
    if hb : b < n then
      let z := r.cachedAnnulusLowerEntry F (order ⟨a,ha⟩) (order ⟨b,hb⟩)
      Dyadic208.encloseComplex (z.re,z.im)
    else zeroRect
  else zeroRect

theorem cachedAnnulusRoundedEntry208_eq (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n → AnnulusCoreIndex F) (a b : ℕ) :
    r.cachedAnnulusRoundedEntry208 F order a b = r.annulusRoundedEntry208 F order a b := by
  simp only [cachedAnnulusRoundedEntry208,annulusRoundedEntry208,cachedAnnulusLowerEntry_eq]

def cachedAnnulusInitial208 (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n → AnnulusCoreIndex F) (columns : ℕ → List ℕ) : LowerTriangle :=
  initializeLowerCandidates n columns (r.cachedAnnulusRoundedEntry208 F order)

theorem cachedAnnulusInitial208_eq (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n → AnnulusCoreIndex F) (columns : ℕ → List ℕ) :
    r.cachedAnnulusInitial208 F order columns = r.annulusInitial208 F order columns := by
  unfold cachedAnnulusInitial208 annulusInitial208
  congr 1
  funext a b
  exact r.cachedAnnulusRoundedEntry208_eq F order a b

end PeriodicAcoustic.Class65.MiddleWindowRow
