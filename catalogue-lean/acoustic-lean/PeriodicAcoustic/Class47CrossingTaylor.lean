import PeriodicAcoustic.Class47BivariateTaylorAnalytic
import PeriodicAcoustic.Class47BivariateTaylorSmooth
import PeriodicAcoustic.Class47AxialSmoothDivision
import PeriodicAcoustic.Class47RankOneAxisVanish

/-! Construct the factored Taylor data from analyticity and the
separated simple crossing hypotheses. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class47

/-- Under rank-one persistence, the analytic entries of a separated
simple Schur crossing supply the complete factored Taylor input. The
pivot slope is the actual transverse derivative. -/
theorem exists_schurFactoredBivariateTaylor₂_of_analyticCrossing
    {ι : Type*} [Fintype ι] {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (hAnalytic : ∀ r m, AnalyticAt ℝ (fun p => S p r m) (0,0))
    (hRank : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), (S p).IsHermitian ∧ (S p).rank ≤ 1)
    (hPivotZero : S (0,0) none none = 0)
    (hPivotAxial : HasDerivAt (fun s : ℝ => S (s,0) none none) 0 0)
    (hColumn : ∀ i : ι, ∀ᶠ η : ℝ in 𝓝 0, S (0,η) (some i) none = 0)
    {aη : ℂ} (hPivot : HasDerivAt (fun η : ℝ => S (0,η) none none) aη 0) (hη : aη ≠ 0) :
    ∃ T : SchurFactoredBivariateTaylor₂ S, T.pivot.transverse = aη := by
  let a (p : ℝ × ℝ) := S p none none
  have ha : AnalyticAt ℝ a (0,0) := hAnalytic none none
  obtain ⟨A,hA₀,hAs,hAη⟩ := exists_schurBivariateTaylor₂_of_analyticAt ha
  have hAxialLine : HasDerivAt (fun s : ℝ => (s,(0:ℝ))) (1,0) 0 :=
    by simpa only [id_eq] using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hTransverseLine : HasDerivAt (fun η : ℝ => ((0:ℝ),η)) (0,1) 0 :=
    by simpa only [id_eq] using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
  have hDA : HasFDerivAt a (fderiv ℝ a (0,0)) (0,0) := ha.differentiableAt.hasFDerivAt
  have hs := hDA.comp_hasDerivAt_of_eq 0 hAxialLine rfl
  have hη' := hDA.comp_hasDerivAt_of_eq 0 hTransverseLine rfl
  have ha_s : fderiv ℝ a (0,0) (1,0) = 0 := hs.unique hPivotAxial
  have ha_η : fderiv ℝ a (0,0) (0,1) = aη := hη'.unique hPivot
  have hU (i : ι) := exists_local_axial_division (n := 2)
    (hAnalytic (some i) none).contDiffAt (hColumn i)
  choose U hUS hUEq _ using hU
  have hW (i j : ι) := by
    have hAxis := eventually_rankOneSchur_axisLowerBlock_vanish hAnalytic hRank hColumn hPivot hη i j
    exact exists_local_axial_square_division_of_line_deriv (n := 2)
      (hAnalytic (some i) (some j)).contDiffAt (hAxis.mono fun _ h => h.1) (hAxis.mono fun _ h => h.2)
  choose W hWS hWEq using hW
  choose TU _ _ _ using fun i => exists_schurBivariateTaylor₂_of_contDiff (hUS i)
  choose TW _ _ _ using fun i j => exists_schurBivariateTaylor₂_of_contDiff (hWS i j)
  exact ⟨⟨A,hA₀.trans hPivotZero,hAs.trans ha_s,U,W,TU,TW,hUEq,hWEq⟩,hAη.trans ha_η⟩

end PeriodicAcoustic.Class47
