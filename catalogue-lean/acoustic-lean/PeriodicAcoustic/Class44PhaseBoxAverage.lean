import PeriodicAcoustic.Class44TotalRankUnfold
import PeriodicAcoustic.Class44WeightedShellSum

/-! Normalized phase area and the selection of a point in the actual box. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PeriodicAcoustic.Class44

def phaseSquareMeasure (p : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))

def normalizedPhaseSquareMeasure (p : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (p^2))⁻¹ • phaseSquareMeasure p

theorem phaseSquareMeasure_box {p : ℝ} (hp : 0 < p) :
    phaseSquareMeasure p (Ioc 0 p ×ˢ Ioc 0 p) = ENNReal.ofReal (p^2) := by
  rw [phaseSquareMeasure, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
    inter_self, Real.volume_Ioc, sub_zero, pow_two, ENNReal.ofReal_mul hp.le]

theorem normalizedPhaseSquareMeasure_box {p : ℝ} (hp : 0 < p) :
    normalizedPhaseSquareMeasure p (Ioc 0 p ×ˢ Ioc 0 p) = 1 := by
  rw [normalizedPhaseSquareMeasure, Measure.smul_apply, smul_eq_mul, phaseSquareMeasure_box hp,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp)).ne' ENNReal.ofReal_ne_top]

theorem normalizedPhaseSquareMeasure_probability {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (normalizedPhaseSquareMeasure p) := by
  constructor
  rw [← univ_prod_univ, normalizedPhaseSquareMeasure, Measure.smul_apply, smul_eq_mul,
    phaseSquareMeasure, Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hp.le, ← pow_two,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp)).ne' ENNReal.ofReal_ne_top]

theorem lintegral_normalizedPhaseSquareMeasure (p : ℝ) (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ b, f b ∂normalizedPhaseSquareMeasure p) =
      (ENNReal.ofReal (p^2))⁻¹ * ∫⁻ b, f b ∂phaseSquareMeasure p := by
  rw [normalizedPhaseSquareMeasure, lintegral_smul_measure, smul_eq_mul]

/-- A strict upper bound on the normalized average selects a phase
inside the period square, even for an integrand controlled only by an
independent measurable majorant. -/
theorem exists_phase_in_box_lt_of_average {p : ℝ} (hp : 0 < p)
    (f : ℝ × ℝ → ℝ≥0∞) (ε : ℝ≥0∞)
    (hAvg : (∫⁻ b, f b ∂normalizedPhaseSquareMeasure p) < ε) :
    ∃ b ∈ Ioc 0 p ×ˢ Ioc 0 p, f b < ε := by
  classical
  by_contra! h
  have hpoint : ∀ b, (Ioc 0 p ×ˢ Ioc 0 p).indicator (fun _ => ε) b ≤ f b := by
    intro b
    by_cases hb : b ∈ Ioc 0 p ×ˢ Ioc 0 p
    · rw [indicator_of_mem hb]
      exact h b hb
    · rw [indicator_of_notMem hb]
      exact zero_le
  have hb := lintegral_mono (μ := normalizedPhaseSquareMeasure p) hpoint
  rw [lintegral_indicator_const (measurableSet_Ioc.prod measurableSet_Ioc),
    normalizedPhaseSquareMeasure_box hp, mul_one] at hb
  exact hAvg.not_ge hb

/-- Select a phase in the period square at every energy using a common
index cutoff and the decaying, weighted Fourier mass. -/
theorem eventually_exists_phase_in_box_of_weightedShell_average
    {ι H X : Type*} (l : Filter ι) {p : ℝ} (hp : 0 < p)
    (w : H → ℝ) (a : ι → H → ℝ) {C : ℝ}
    (hw₀ : ∀ h, 0 ≤ w h) (hw : Tendsto w cofinite (𝓝 0))
    (ha₀ : ∀ i h, 0 ≤ a i h) (ha : ∀ i, Summable (a i))
    (hC : 0 ≤ C) (hMass : ∀ i, (∑' h, a i h) ≤ C)
    (hvan : ∀ h, Tendsto (fun i => a i h) l (𝓝 0))
    (shellMass : ι → X → ℝ × ℝ → ℝ≥0∞)
    (havg : ∀ᶠ i in l, ∀ E, (∫⁻ b, shellMass i E b ∂normalizedPhaseSquareMeasure p) ≤
      ENNReal.ofReal (∑' h, w h * a i h)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ E, ∃ b ∈ Ioc 0 p ×ˢ Ioc 0 p, shellMass i E b < ENNReal.ofReal ε := by
  have hsum := tendsto_weightedShellSum_zero l w a hw₀ hw ha₀ ha hC hMass hvan
  filter_upwards [havg, hsum.eventually (Iio_mem_nhds hε)] with i hi hsum
  intro E
  exact exists_phase_in_box_lt_of_average hp (shellMass i E)
    (ENNReal.ofReal ε) ((hi E).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hsum))

end PeriodicAcoustic.Class44
