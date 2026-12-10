import PeriodicAcoustic.Class47RankOnePivot
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic

/-! The simple transverse pivot and the separated axial slice force the
lower Schur block and its first axial derivative to vanish along the slice
under local rank-one persistence. -/

noncomputable section

open Filter
open scoped Topology ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class47

private theorem eventually_zero_of_punctured {f : ℝ → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ᶠ η : ℝ in 𝓝[≠] 0, f η = 0) :
    ∀ᶠ η : ℝ in 𝓝 0, f η = 0 := by
  have hlim : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 (0:ℂ)) :=
    tendsto_const_nhds.congr' (h.mono (fun _ h₀ => h₀.symm))
  have hzero : f 0 = 0 :=
    tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) hlim
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with η hη
  by_cases he : η = 0
  · simpa only [he] using hzero
  · exact hη he

private theorem hasDerivAt_axial_slice {f : ℝ × ℝ → ℂ} {η : ℝ}
    (hf : DifferentiableAt ℝ f (0,η)) :
    HasDerivAt (fun s : ℝ => f (s,η)) (fderiv ℝ f (0,η) (1,0)) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 η))

private theorem continuousAt_axial_slice_fderiv {f : ℝ × ℝ → ℂ}
    (hf : AnalyticAt ℝ f (0,0)) :
    ContinuousAt (fun η : ℝ => fderiv ℝ f (0,η) (1,0)) 0 := by
  have hc : ContinuousAt (fun η : ℝ => ((0:ℝ),η)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hd : ContDiffAt ℝ 1 f (0,0) := hf.contDiffAt
  exact ((ContinuousLinearMap.apply ℝ ℂ ((1:ℝ),(0:ℝ))).continuous.continuousAt).comp
    ((hd.continuousAt_fderiv (by decide)).comp hc)

/-- Under local Hermitian rank at most one, the vanishing of the crossing
column on the separated slice and the simple transverse pivot imply that
each lower-block entry and its first axial derivative vanish on that slice
through the crossing. -/
theorem eventually_rankOneSchur_axisLowerBlock_vanish
    {ι : Type*} [Fintype ι] {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (hAnalytic : ∀ r m, AnalyticAt ℝ (fun p => S p r m) (0,0))
    (hRank : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), (S p).IsHermitian ∧ (S p).rank ≤ 1)
    (hColumn : ∀ i : ι, ∀ᶠ η : ℝ in 𝓝 0, S (0,η) (some i) none = 0)
    {aη : ℂ} (hPivot : HasDerivAt (fun η : ℝ => S (0,η) none none) aη 0)
    (hη : aη ≠ 0) (i j : ι) :
    ∀ᶠ η : ℝ in 𝓝 0, S (0,η) (some i) (some j) = 0 ∧
      HasDerivAt (fun s : ℝ => S (s,η) (some i) (some j)) 0 0 := by
  let a (p : ℝ × ℝ) := S p none none
  let u (p : ℝ × ℝ) := S p (some i) none
  let w (p : ℝ × ℝ) := S p (some j) none
  let v (p : ℝ × ℝ) := S p (some i) (some j)
  let dv (η : ℝ) := fderiv ℝ v (0,η) (1,0)
  let q (η : ℝ) := ((0:ℝ),η)
  have hqCont : ContinuousAt q 0 := continuousAt_const.prodMk continuousAt_id
  have hq : Tendsto q (𝓝 0) (𝓝 (0,0)) := hqCont
  have hA : AnalyticAt ℝ a (0,0) := hAnalytic none none
  have hU : AnalyticAt ℝ u (0,0) := hAnalytic (some i) none
  have hW : AnalyticAt ℝ w (0,0) := hAnalytic (some j) none
  have hV : AnalyticAt ℝ v (0,0) := hAnalytic (some i) (some j)
  have hSlicedRank : ∀ᶠ η : ℝ in 𝓝 0, ∀ᶠ s : ℝ in 𝓝 0,
      (S (s,η)).IsHermitian ∧ (S (s,η)).rank ≤ 1 := by
    rw [nhds_prod_eq] at hRank
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hRank
    filter_upwards [hQ] with η hh
    exact hP.mono (fun s hs => hPQ hs hh)
  have hNe : ∀ᶠ η : ℝ in 𝓝[≠] 0, a (q η) ≠ 0 := hPivot.eventually_ne hη
  have hPunctured : ∀ᶠ η : ℝ in 𝓝[≠] 0, v (q η) = 0 ∧ dv η = 0 := by
    filter_upwards [hNe,hSlicedRank.filter_mono nhdsWithin_le_nhds,
      (hColumn i).filter_mono nhdsWithin_le_nhds,(hColumn j).filter_mono nhdsWithin_le_nhds,
      (hq.eventually hA.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      (hq.eventually hU.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      (hq.eventually hW.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      (hq.eventually hV.eventually_analyticAt).filter_mono nhdsWithin_le_nhds] with η hne hR hu hw ha huA hwA hvA
    have hMinor : (fun s => a (s,η)*v (s,η)) =ᶠ[𝓝 (0:ℝ)]
        fun s => u (s,η)*conj (w (s,η)) :=
      hR.mono (fun s hs => (rankOneSchur_pivot (S (s,η)) hs.1 hs.2).1 i j)
    have hV₀ : v (q η) = 0 := by
      have h₀ := hMinor.self_of_nhds
      change a (q η)*v (q η) = S (0,η) (some i) none*conj (S (0,η) (some j) none) at h₀
      rw [hu,zero_mul] at h₀
      exact (mul_eq_zero.mp h₀).resolve_left hne
    have hDerivW := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_axial_slice hwA.differentiableAt)
    have hDerivR : HasDerivAt (fun s => u (s,η)*conj (w (s,η))) 0 0 := by
      have h := (hasDerivAt_axial_slice huA.differentiableAt).mul hDerivW
      change HasDerivAt (fun s => u (s,η)*conj (w (s,η)))
        (fderiv ℝ u (0,η) (1,0)*conj (S (0,η) (some j) none) +
          S (0,η) (some i) none*conj (fderiv ℝ w (0,η) (1,0))) 0 at h
      simpa only [hu,hw,map_zero,mul_zero,zero_mul,zero_add] using h
    have hDerivL : HasDerivAt (fun s => a (s,η)*v (s,η)) (a (q η)*dv η) 0 := by
      have h := (hasDerivAt_axial_slice ha.differentiableAt).mul
        (hasDerivAt_axial_slice hvA.differentiableAt)
      change HasDerivAt (fun s => a (s,η)*v (s,η))
        (fderiv ℝ a (0,η) (1,0)*v (q η)+a (q η)*dv η) 0 at h
      simpa only [hV₀,mul_zero,zero_add] using h
    exact ⟨hV₀,(mul_eq_zero.mp (hDerivL.unique (hDerivR.congr_of_eventuallyEq hMinor))).resolve_left hne⟩
  have hV₀ := eventually_zero_of_punctured (hV.continuousAt.comp hqCont)
    (hPunctured.mono (fun _ h => h.1))
  have hV₁ := eventually_zero_of_punctured (continuousAt_axial_slice_fderiv hV)
    (hPunctured.mono (fun _ h => h.2))
  filter_upwards [hV₀,hV₁,hq.eventually hV.eventually_analyticAt] with η h₀ h₁ hAη
  exact ⟨h₀,h₁ ▸ hasDerivAt_axial_slice hAη.differentiableAt⟩

end PeriodicAcoustic.Class47
