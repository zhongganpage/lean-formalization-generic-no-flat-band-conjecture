import PeriodicAcoustic.Class60EffectiveHighEnergy
import Mathlib.Analysis.Normed.Group.Tannery

/-! Finite signed graph tests extend to the absolutely summable full
physical Fourier form. -/

noncomputable section

open Filter UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

theorem tendsto_stationarySignedFiniteForm (A : TrigTensor) (a θ : ℝ) (hθ : θ ≠ 0)
    (u : formGraph 0) :
    let f := mFourierCoeff (formGraphValue 0 u)
    Tendsto (fun F : Finset Index => stationarySignedFiniteForm A a θ F f) atTop
      (𝓝 (stationarySignedFourierForm A a θ f)) := by
  classical
  let f := mFourierCoeff (formGraphValue 0 u)
  let c (F : Finset Index) (n : Index) := if n ∈ F then f n else 0
  have hEq (F : Finset Index) :
      stationarySignedFiniteForm A a θ F f = stationarySignedFourierForm A a θ (c F) := by
    rw [stationarySignedFourierForm_eq_finite_of_support A a θ F (c F)
      (fun n hn => by simp [c, hn])]
    unfold stationarySignedFiniteForm
    exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => by
      simp only [c, ite_eq_left hn, ite_eq_left hm]
  change Tendsto (fun F : Finset Index => stationarySignedFiniteForm A a θ F f) atTop
    (𝓝 (stationarySignedFourierForm A a θ f))
  simp_rw [hEq, stationarySignedFourierForm]
  apply tendsto_finsetSum
  intro g _
  change Tendsto (fun F : Finset Index => ∑' n : Index, stationarySignedFourierTerm A a θ (c F) n g)
    atTop (𝓝 (∑' n : Index, stationarySignedFourierTerm A a θ f n g))
  apply tendsto_tsum_of_dominated_convergence (stationarySignedFourierTerm_summable_norm A a θ hθ u g)
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({n, n - g} : Finset Index)] with F hF
    have h₁ : n ∈ F := hF (by simp)
    have h₂ : n - g ∈ F := hF (by simp)
    simp only [stationarySignedFourierTerm, c, ite_eq_left h₁, ite_eq_left h₂]
  · apply Eventually.of_forall
    intro F n
    change ‖stationarySignedFourierTerm A a θ (c F) n g‖ ≤
      ‖stationarySignedFourierTerm A a θ f n g‖
    by_cases hn : n ∈ F <;> by_cases hm : n - g ∈ F <;>
      simp only [stationarySignedFourierTerm, c, hn, hm, ite_true, ite_false,
        map_zero, mul_zero, zero_mul, Complex.zero_re, norm_zero, norm_nonneg, le_refl]

theorem stationarySignedFourierForm_lower_of_finite_tests (A : TrigTensor) (a θ δ : ℝ)
    (hθ : θ ≠ 0)
    (h : ∀ (F : Finset Index) (f : Index → ℂ), δ * (∑ n ∈ F, ‖f n‖ ^ 2) ≤
      stationarySignedFiniteForm A a θ F f) (u : formGraph 0) :
    δ * ‖formGraphValue 0 u‖ ^ 2 ≤
      stationarySignedFourierForm A a θ (mFourierCoeff (formGraphValue 0 u)) := by
  let f := mFourierCoeff (formGraphValue 0 u)
  have hSum : HasSum (fun n : Index => ‖f n‖ ^ 2) (‖formGraphValue 0 u‖ ^ 2) := by
    rw [← mass_eq_norm, mass_fourierCoeff]
    exact hasSum_sq_mFourierCoeff _
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hSum)
    (tendsto_stationarySignedFiniteForm A a θ hθ u) (Eventually.of_forall fun F => h F f)

end PeriodicAcoustic.Class60
