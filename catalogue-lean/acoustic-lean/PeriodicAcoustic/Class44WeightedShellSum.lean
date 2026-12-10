import PeriodicAcoustic.Class39WeightedCoefficientTail
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Passing from the coefficientwise limits and decaying shell weights
in Class 44 to one small phase for each energy. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PeriodicAcoustic.Class44

/-- The weighted shell sum vanishes when its coefficients vanish pointwise,
its nonnegative Parseval mass is uniformly bounded, and the weight tends
to zero off finite sets. -/
theorem tendsto_weightedShellSum_zero
    {ι H : Type*} (l : Filter ι) (w : H → ℝ) (a : ι → H → ℝ) {C : ℝ}
    (hw₀ : ∀ h, 0 ≤ w h) (hw : Tendsto w cofinite (𝓝 0))
    (ha₀ : ∀ i h, 0 ≤ a i h) (ha : ∀ i, Summable (a i))
    (hC : 0 ≤ C) (hMass : ∀ i, (∑' h, a i h) ≤ C)
    (hvan : ∀ h, Tendsto (fun i => a i h) l (𝓝 0)) :
    Tendsto (fun i => ∑' h, w h * a i h) l (𝓝 0) := by
  classical
  apply Class39.tendsto_weighted_tsum_of_uniform_mass l a w hC ha₀ hw₀ ha hMass hvan
  intro δ hδ
  have hout : {h | w h < δ} ∈ (cofinite : Filter H) := hw (Iio_mem_nhds hδ)
  let S := (mem_cofinite.mp hout).toFinset
  refine ⟨S,fun h hh => ?_⟩
  have h' : h ∈ {h | w h < δ} := by
    by_contra hn
    exact hh ((Set.Finite.mem_toFinset _).mpr hn)
  exact h'.le

/-- A shell average bounded by the weighted sum gives a small phase at
each energy, with one index cutoff valid at every energy. -/
theorem eventually_exists_phase_of_weightedShell_average
    {ι H X B : Type*} [MeasurableSpace B]
    (l : Filter ι) (μ : Measure B) [IsProbabilityMeasure μ]
    (w : H → ℝ) (a : ι → H → ℝ) {C : ℝ}
    (hw₀ : ∀ h, 0 ≤ w h) (hw : Tendsto w cofinite (𝓝 0))
    (ha₀ : ∀ i h, 0 ≤ a i h) (ha : ∀ i, Summable (a i))
    (hC : 0 ≤ C) (hMass : ∀ i, (∑' h, a i h) ≤ C)
    (hvan : ∀ h, Tendsto (fun i => a i h) l (𝓝 0))
    (shellMass : ι → X → B → ℝ≥0∞)
    (haverage : ∀ᶠ i in l, ∀ E, (∫⁻ b, shellMass i E b ∂μ) ≤
      ENNReal.ofReal (∑' h, w h * a i h))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ E, ∃ b, shellMass i E b < ENNReal.ofReal ε := by
  have hsum := tendsto_weightedShellSum_zero l w a hw₀ hw ha₀ ha hC hMass hvan
  filter_upwards [haverage,hsum.eventually (Iio_mem_nhds hε)] with i havg hsmall
  intro E
  by_contra! h
  have hϵ : ENNReal.ofReal ε ≤ ∫⁻ b, shellMass i E b ∂μ := by
    simpa only [lintegral_const,measure_univ,mul_one] using
      (lintegral_mono (μ := μ) (f := fun _ : B => ENNReal.ofReal ε)
        (g := shellMass i E) h)
  exact (not_lt_of_ge (hϵ.trans (havg E))) ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hsmall)

end PeriodicAcoustic.Class44
