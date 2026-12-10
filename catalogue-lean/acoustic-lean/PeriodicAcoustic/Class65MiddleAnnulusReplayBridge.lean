import PeriodicAcoustic.Class65MiddleSparseAnnulus
import PeriodicAcoustic.Class63Interval208Replay
import PeriodicAcoustic.Class63SparseLiftEnclosure

/-! The existing exact dyadic LDL checker certifies the positive count
of the literal annulus lower matrix under any verified pivot order. -/

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59 PeriodicAcoustic.Class52
  PeriodicAcoustic.Class52.IntervalReplay

def annulusRoundedEntry208 (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n → AnnulusCoreIndex F) (a b : ℕ) : DyadicComplexRect :=
  if ha : a < n then
    if hb : b < n then
      let z := r.sparseAnnulusLowerEntry F (order ⟨a,ha⟩) (order ⟨b,hb⟩)
      Dyadic208.encloseComplex (z.re,z.im)
    else zeroRect
  else zeroRect

noncomputable def annulusReplayEntry (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n → AnnulusCoreIndex F) (a b : ℕ) : ℂ :=
  if ha : a < n then
    if hb : b < n then r.annulusLowerMatrix F (order ⟨a,ha⟩) (order ⟨b,hb⟩)
    else 0
  else 0

def annulusInitial208 (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n → AnnulusCoreIndex F) (columns : ℕ → List ℕ) : LowerTriangle :=
  initializeLowerCandidates n columns (r.annulusRoundedEntry208 F order)

theorem annulusInitial208_encloses (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n → AnnulusCoreIndex F) (columns : ℕ → List ℕ)
    (hOmit : ∀ a b : Fin n, b.val ≤ a.val → b.val ∉ columns a.val →
      r.sparseAnnulusLowerEntry F (order a) (order b) = 0) :
    Dyadic208.Encloses208 n 0 (r.annulusInitial208 F order columns) (r.annulusReplayEntry F order) := by
  intro a b _ hba ha
  have hb := lt_of_le_of_lt hba ha
  rw [annulusInitial208,lookup_initializeLowerCandidates _ _ _ hba ha]
  let z := r.sparseAnnulusLowerEntry F (order ⟨a,ha⟩) (order ⟨b,hb⟩)
  have hExact : r.annulusReplayEntry F order a b = z.toComplex := by
    rw [annulusReplayEntry,dite_eq_left ha,dite_eq_left hb]
    change (r.annulusLowerEntry F (order ⟨a,ha⟩) (order ⟨b,hb⟩)).toComplex = z.toComplex
    exact congrArg (fun w : GaussianRat => w.toComplex)
      (r.sparseAnnulusLowerEntry_eq F (order ⟨a,ha⟩) (order ⟨b,hb⟩)).symm
  rw [hExact]
  by_cases hc : b ∈ columns a
  · rw [ite_eq_left hc,annulusRoundedEntry208,dite_eq_left ha,dite_eq_left hb]
    simpa only [GaussianRat.toComplex_eq] using Dyadic208.rectContains_encloseComplex (z.re,z.im)
  · have hz : z = 0 := hOmit ⟨a,ha⟩ ⟨b,hb⟩ hba hc
    rw [ite_eq_right hc,hz,map_zero]
    exact Dyadic208.rectContains_zeroRect

theorem annulusPositiveCount_of_replay208 (r : MiddleWindowRow) (F : Finset TransverseIndex)
    {n : ℕ} (order : Fin n ≃ AnnulusCoreIndex F) (columns : ℕ → List ℕ)
    (hOmit : ∀ a b : Fin n, b.val ≤ a.val → b.val ∉ columns a.val →
      r.sparseAnnulusLowerEntry F (order a) (order b) = 0)
    (pivots : List DyadicInterval)
    (hReplay : Dyadic208.replay208 n (r.annulusInitial208 F order columns) = .ok pivots)
    (hSeparated : ∀ p ∈ pivots, Dyadic208.separatedAt72 p)
    (hNegative : negativeCount (pivots.map Dyadic208.coarsen) = 4*F.card) :
    {j | 0 < (r.annulusLowerMatrix_isHermitian F).eigenvalues j}.ncard = 4*F.card := by
  classical
  let hA := r.annulusLowerMatrix_isHermitian F
  let ν := hA.eigenvalues
  have hEntry (a b : Fin n) : r.annulusReplayEntry F order a.val b.val =
      r.annulusLowerMatrix F (order a) (order b) := by
    simp only [annulusReplayEntry,dite_eq_left a.isLt,dite_eq_left b.isLt,Fin.eta]
  obtain ⟨hNeg₀,hNz₀⟩ := Dyadic208.replay208_inertia_of_finEntries (hA.submatrix order) hEntry
    (r.annulusInitial208_encloses F order columns hOmit) hReplay hSeparated
  have hNeg : {j | ν j < 0}.ncard = 4*F.card :=
    (hermitian_submatrix_equiv_eigenvalue_count hA order (fun x => x < 0)).symm.trans (hNeg₀.trans hNegative)
  have hNz : ∀ j, ν j ≠ 0 := (hermitian_submatrix_equiv_eigenvalues_nonzero hA order).mp hNz₀
  let E : {j // 0 < ν j} ≃ {j // ¬ ν j < 0} := {
    toFun := fun j => ⟨j.val,not_lt_of_ge j.prop.le⟩
    invFun := fun j => ⟨j.val,lt_of_le_of_ne (le_of_not_gt j.prop) (hNz j.val).symm⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have hCountNeg : Fintype.card {j // ν j < 0} = 4*F.card :=
    (Set.fintypeCard_eq_ncard {j | ν j < 0}).trans hNeg
  have hCard : Fintype.card (AnnulusCoreIndex F) = 8*F.card := by simp [AnnulusCoreIndex,LiftRow]
  change {j | 0 < ν j}.ncard = 4*F.card
  calc
    _ = Fintype.card {j // 0 < ν j} := (Set.fintypeCard_eq_ncard {j | 0 < ν j}).symm
    _ = Fintype.card {j // ¬ ν j < 0} := Fintype.card_congr E
    _ = Fintype.card (AnnulusCoreIndex F)-Fintype.card {j // ν j < 0} :=
      Fintype.card_subtype_compl (fun j => ν j < 0)
    _ = _ := by rw [hCountNeg,hCard]; omega

end PeriodicAcoustic.Class65.MiddleWindowRow
