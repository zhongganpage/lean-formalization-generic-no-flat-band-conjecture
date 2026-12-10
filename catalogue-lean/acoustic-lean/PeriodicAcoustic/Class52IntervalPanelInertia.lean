import PeriodicAcoustic.Class52IntervalPanels
import PeriodicAcoustic.Class52IntervalReplayInertia
import PeriodicAcoustic.Class52HermitianPositiveScale

/-! A successful Class 52 interval replay discharges the exact finite
spectral comparisons of the physical endpoint matrices. -/

open Matrix
open scoped Matrix

namespace PeriodicAcoustic.Class52

namespace IntervalReplay

theorem panelPhysicalMatrix_isHermitian (r : WindowRow) (wholeOnly : Bool) :
    (panelPhysicalMatrix r wholeOnly).IsHermitian := by
  cases wholeOnly
  · exact r.upperMatrix_isHermitian
  · exact r.lowerMatrix_isHermitian

/-- A verified report gives the negative count of the original matrix
and excludes zero from its finite spectrum. -/
theorem panelAccepted_spectral {r : WindowRow} {wholeOnly : Bool}
    (h : panelAccepted r wholeOnly = true) :
    let hM := panelPhysicalMatrix_isHermitian r wholeOnly
    {i | hM.eigenvalues i < 0}.ncard = r.negativeCount ∧ ∀ i, hM.eigenvalues i ≠ 0 := by
  let M := panelPhysicalMatrix r wholeOnly
  let hM : M.IsHermitian := panelPhysicalMatrix_isHermitian r wholeOnly
  let e := class52PivotIndexEquiv r.gamma1 r.gamma2 r.indices
  let hS := hM.smul (Complex.conj_ofReal (50 : ℝ))
  obtain ⟨pivots, hp, hc⟩ := panelAccepted_replay h
  have hentry (i j : Fin r.indices.card) :
      exactPanelEntry r wholeOnly i j = (((50 : ℝ) : ℂ) • M) (e i) (e j) := by
    simpa only [e, M, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_ofNat,
      class52PivotIndexEquiv_apply] using exactPanelEntry_eq_physical r wholeOnly i j
  have hscaled := replay_inertia_of_reindex hS e hentry (panelInitialTriangle_encloses r wholeOnly) hp
  have hscale := hermitian_positiveScale_inertia hM (by norm_num : 0 < (50 : ℝ))
  exact ⟨hscale.1.symm.trans (hscaled.1.trans hc), hscale.2.mp hscaled.2⟩

end IntervalReplay

namespace WindowRow

/-- A successful replay at both source endpoints proves the exact
matching counts and nonsingularity used by the physical bracket. -/
theorem endpointInertia_of_panelAccepted {r : WindowRow}
    (hUpper : IntervalReplay.panelAccepted r false = true)
    (hLower : IntervalReplay.panelAccepted r true = true) : r.EndpointInertia := by
  have hU := IntervalReplay.panelAccepted_spectral hUpper
  have hL := IntervalReplay.panelAccepted_spectral hLower
  exact ⟨hU.1, hL.1, hU.2, hL.2⟩

end WindowRow

theorem windowRow_endpointInertia_of_panelAccepted
    (h : ∀ i : Fin 14, IntervalReplay.panelAccepted (windowRow i) false = true ∧
      IntervalReplay.panelAccepted (windowRow i) true = true) :
    ∀ i : Fin 14, (windowRow i).EndpointInertia :=
  fun i => WindowRow.endpointInertia_of_panelAccepted (h i).1 (h i).2

end PeriodicAcoustic.Class52
