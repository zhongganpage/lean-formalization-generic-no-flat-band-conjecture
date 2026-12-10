import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Exact scalar Neumann-series test for the one-dimensional Schur block. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Remark149

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]

def scalarResolvent (S : M) (φ : M →L[ℝ] ℂ) (t : ℝ) : ℂ :=
  φ (Ring.inverse (1 - t • S))

def scalarResolventSeries (S : M) (φ : M →L[ℝ] ℂ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  φ.compFormalMultilinearSeries (fun j => ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (S^j))

theorem scalarResolvent_hasFPowerSeriesAt (S : M) (φ : M →L[ℝ] ℂ) :
    HasFPowerSeriesAt (scalarResolvent S φ) (scalarResolventSeries S φ) 0 :=
  (φ.comp_hasFPowerSeriesOnBall
    (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul (𝕜 := ℝ) S)).hasFPowerSeriesAt

omit [CompleteSpace M] in
theorem scalarResolventSeries_eq_zero_iff (S : M) (φ : M →L[ℝ] ℂ) :
    scalarResolventSeries S φ = 0 ↔ ∀ j, φ (S^j) = 0 := by
  have hcoeff (j : ℕ) (w : Fin j → ℝ) :
      scalarResolventSeries S φ j w = (∏ i, w i) • φ (S^j) := by
    change φ (ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (S^j) w) = _
    rw [ContinuousMultilinearMap.mkPiRing_apply, map_smul]
  constructor
  · intro h j
    have hj := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℂ => p j (fun _ => 1)) h
    change scalarResolventSeries S φ j (fun _ => 1) = 0 at hj
    rw [hcoeff, Finset.prod_const_one, one_smul] at hj
    exact hj
  · intro h
    funext j
    apply ContinuousMultilinearMap.ext
    intro v
    change scalarResolventSeries S φ j v = 0
    rw [hcoeff, h j, smul_zero]

/-- In the reciprocal parameter, the reduced scalar has zero germ exactly
when its constant coefficient and every signed moment vanish. -/
theorem schur_scalar_zero_germ_iff (S : M) (φ : M →L[ℝ] ℂ) (c : ℂ) :
    (∀ᶠ t : ℝ in 𝓝[≠] 0, c + (t : ℂ) * scalarResolvent S φ t = 0) ↔
      c = 0 ∧ ∀ j, φ (S^j) = 0 := by
  have hG := scalarResolvent_hasFPowerSeriesAt S φ
  have hI : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) 0 := Complex.ofRealCLM.analyticAt _
  have hA : AnalyticAt ℝ (fun t : ℝ => c + (t : ℂ) * scalarResolvent S φ t) 0 :=
    analyticAt_const.add (hI.mul hG.analyticAt)
  constructor
  · intro hz
    have hLoc := hA.frequently_zero_iff_eventually_zero.mp hz.frequently
    have hc : c = 0 := by simpa using hLoc.self_of_nhds
    refine ⟨hc, ?_⟩
    have hGz : ∀ᶠ t : ℝ in 𝓝[≠] 0, scalarResolvent S φ t = 0 := by
      have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := by
        change ({0} : Set ℝ)ᶜ ∈ 𝓝[({0} : Set ℝ)ᶜ] 0
        exact self_mem_nhdsWithin
      filter_upwards [hz, hn] with t ht ht0
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      rw [hc, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_left ht'
    have hReal := hG.analyticAt.frequently_zero_iff_eventually_zero.mp hGz.frequently
    exact (scalarResolventSeries_eq_zero_iff S φ).mp (hG.eq_zero_of_eventually hReal)
  · rintro ⟨rfl, hzero⟩
    rw [(scalarResolventSeries_eq_zero_iff S φ).mpr hzero] at hG
    filter_upwards [nhdsWithin_le_nhds hG.eventually_eq_zero] with t ht
    simp [ht]

end PeriodicAcoustic.Remark149
