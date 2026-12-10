import PeriodicAcoustic.Class63LiftFiniteEntries
import PeriodicAcoustic.Class52IntervalReplayInertia
import PeriodicAcoustic.Class53NegativeCountOrder
import PeriodicAcoustic.Class53UpperInertiaComparison

/-! Soundness of a successful directed replay of the literal lift
comparison and of the two-sided Hermitian Schur sandwich. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

/-- Exact entry oracle in any certified ordering of the finite core. -/
def literalReplayEntries (i : Fin 7) (upper : Bool)
    (order : Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i))
    (a b : ℕ) : ℂ :=
  if ha : a < (windowRow i).liftSize then
    if hb : b < (windowRow i).liftSize then
      finiteComparisonMatrix (windowRow i) upper (order ⟨a,ha⟩) (order ⟨b,hb⟩)
    else 0
  else 0

/-- A replay of an enclosing initialization for either actual
comparison certifies its reported count and excludes all zero pivots
from the physical finite matrix spectrum. -/
theorem literalComparison_inertia_of_replay (i : Fin 7) (upper : Bool)
    (order : Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i))
    (S : LowerTriangle) (pivots : List DyadicInterval)
    (hInit : Encloses (windowRow i).liftSize 0 S (literalReplayEntries i upper order))
    (hReplay : replay (windowRow i).liftSize S = .ok pivots)
    (hCount : negativeCount pivots = (windowRow i).negativeCount) :
    let hM := finiteComparisonMatrix_isHermitian (windowRow i) upper
    {a | hM.eigenvalues a < 0}.ncard = (windowRow i).negativeCount ∧
      ∀ a, hM.eigenvalues a ≠ 0 := by
  have hEntry (a b : Fin (windowRow i).liftSize) : literalReplayEntries i upper order a.val b.val =
      finiteComparisonMatrix (windowRow i) upper (order a) (order b) := by
    simp only [literalReplayEntries,dite_eq_left a.isLt,dite_eq_left b.isLt,Fin.eta]
  obtain ⟨hNeg,hNz⟩ := replay_inertia_of_reindex
    (finiteComparisonMatrix_isHermitian (windowRow i) upper) order hEntry hInit hReplay
  exact ⟨hNeg.trans hCount,hNz⟩

/-- Equal nonsingular Hermitian comparison inertias certify the
intermediate finite Schur matrix. The comparisons need not share their
eigenvectors. -/
theorem finiteSchur_inertia_of_bracket {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L A U : Matrix ι ι ℂ} (hL : L.IsHermitian) (hA : A.IsHermitian) (hU : U.IsHermitian)
    (hLo : ∀ x : ι → ℂ, (star x ⬝ᵥ L *ᵥ x).re ≤ (star x ⬝ᵥ A *ᵥ x).re)
    (hHi : ∀ x : ι → ℂ, (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ U *ᵥ x).re)
    (hCount : {i | hL.eigenvalues i < 0}.ncard = {i | hU.eigenvalues i < 0}.ncard)
    (hNz : ∀ i, hL.eigenvalues i ≠ 0) :
    {i | hA.eigenvalues i < 0}.ncard = {i | hL.eigenvalues i < 0}.ncard ∧
      ∀ i, hA.eigenvalues i ≠ 0 := by
  have hAl := Class53.matrix_negative_count_le_of_quadratic_order hL hA hLo
  have hUa := Class53.matrix_negative_count_le_of_quadratic_order hA hU hHi
  have hEq := le_antisymm hAl (hCount.le.trans hUa)
  exact ⟨hEq,Class53.upper_eigenvalues_nonzero_of_quadratic_order_and_equal_count hL hA hLo hEq hNz⟩

section QuadraticBounds

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The entire exterior Schur correction is measured by the boundary
Gram, with the operator norm of the exterior inverse as its prefactor. -/
theorem exteriorSchurCorrection_abs_le (C : Y →L[ℂ] X) (Dinv : Y →L[ℂ] Y)
    {δ : ℝ} (hD : ‖Dinv‖ ≤ δ) (u : X) :
    |(inner ℂ u (C (Dinv (C.adjoint u)))).re| ≤ δ*‖C.adjoint u‖^2 := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  calc
    _ ≤ ‖inner ℂ (C.adjoint u) (Dinv (C.adjoint u))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖C.adjoint u‖*‖Dinv (C.adjoint u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖C.adjoint u‖*(δ*‖C.adjoint u‖) :=
      mul_le_mul_of_nonneg_left ((Dinv.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- A midpoint free lift bound and an exterior inverse bound give both
source comparison inequalities for the full Schur quadratic form. -/
theorem liftSchur_quadratic_bracket (Z Z₀ : X →L[ℂ] X) (C : Y →L[ℂ] X) (Dinv : Y →L[ℂ] Y)
    {r δ : ℝ} (hZ : ‖Z-Z₀‖ ≤ r) (hD : ‖Dinv‖ ≤ δ) (u : X) :
    let err := r*‖u‖^2+δ*‖C.adjoint u‖^2
    let middle := (inner ℂ u (Z u-C (Dinv (C.adjoint u)))).re
    (inner ℂ u (Z₀ u)).re-err ≤ middle ∧ middle ≤ (inner ℂ u (Z₀ u)).re+err := by
  have hDiff : |(inner ℂ u (Z u-Z₀ u)).re| ≤ r*‖u‖^2 := by
    calc
      _ ≤ ‖inner ℂ u (Z u-Z₀ u)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u‖*‖Z u-Z₀ u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖*(r*‖u‖) := mul_le_mul_of_nonneg_left
        (((Z-Z₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have he := abs_le.mp hDiff
  have hd := abs_le.mp (exteriorSchurCorrection_abs_le C Dinv hD u)
  simp only [inner_sub_right,Complex.sub_re] at he ⊢
  exact ⟨by linarith only [he.1,hd.2],by linarith only [he.2,hd.1]⟩

end QuadraticBounds

end PeriodicAcoustic.Class63
