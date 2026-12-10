import PeriodicAcoustic.Class44PhaseBoxAverage

/-! Selecting the phase for the fast shell outside a small measurable
exceptional phase set from the slow shell. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class42

open Class44

/-- A bound in physical phase area implies the required half-area bound
for normalized measure on the period square. -/
theorem normalizedPhaseSquareMeasure_le_half_of_volume
    {p : ℝ} (hp : 0 < p) {bad : Set (ℝ × ℝ)}
    (hArea : volume bad ≤ ENNReal.ofReal (p^2/2)) :
    normalizedPhaseSquareMeasure p bad ≤ 1/2 := by
  have hraw : phaseSquareMeasure p bad ≤ volume bad := by
    rw [phaseSquareMeasure, Measure.prod_restrict]
    exact Measure.restrict_apply_le _ _
  have hP : ENNReal.ofReal (p^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp)).ne'
  rw [normalizedPhaseSquareMeasure, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ (ENNReal.ofReal (p^2))⁻¹ * ENNReal.ofReal (p^2/2) :=
      mul_le_mul_right (hraw.trans hArea) _
    _ = 1/2 := by
      rw [show p^2/2 = p^2*(1/2) by ring, ENNReal.ofReal_mul (sq_nonneg p), ← mul_assoc,
        ENNReal.inv_mul_cancel hP ENNReal.ofReal_ne_top, one_mul]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
      norm_num

/-- A half-budget average admits a small phase outside any measurable
set occupying at most half of the normalized phase square. -/
theorem exists_phase_in_box_outside_lt_of_half_average
    {p : ℝ} (hp : 0 < p) (f : ℝ × ℝ → ℝ≥0∞) {bad : Set (ℝ × ℝ)}
    (hbad : MeasurableSet bad) (hArea : normalizedPhaseSquareMeasure p bad ≤ 1/2)
    {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    (hAvg : (∫⁻ b, f b ∂normalizedPhaseSquareMeasure p) < ε/2) :
    ∃ b ∈ Ioc 0 p ×ˢ Ioc 0 p, b ∉ bad ∧ f b < ε := by
  let μ := normalizedPhaseSquareMeasure p
  let g := bad.indicator (fun _ : ℝ × ℝ => ε)
  have hg : Measurable g := measurable_const.indicator hbad
  have hInt : (∫⁻ b, (f b+g b) ∂μ) < ε := by
    rw [lintegral_add_right _ hg]
    have hPenalty : (∫⁻ b, g b ∂μ) ≤ ε/2 := by
      rw [show g = bad.indicator (fun _ => ε) from rfl, lintegral_indicator_const hbad]
      rw [div_eq_mul_inv] at hArea ⊢
      simpa only [one_mul,mul_comm] using mul_le_mul_left hArea ε
    calc
      _ ≤ (∫⁻ b, f b ∂μ)+ε/2 := add_le_add le_rfl hPenalty
      _ < ε/2+ε/2 := ENNReal.add_lt_add_right (by finiteness) hAvg
      _ = ε := ENNReal.add_halves _
  obtain ⟨b,hb,hSmall⟩ := exists_phase_in_box_lt_of_average hp (fun b => f b+g b) ε hInt
  have hf : f b ≤ f b+g b := le_add_of_nonneg_right zero_le
  refine ⟨b,hb,?_,hf.trans_lt hSmall⟩
  intro hin
  have hEq : g b = ε := indicator_of_mem hin _
  have hg' : ε ≤ f b+g b := by
    rw [← hEq]
    exact le_add_of_nonneg_left zero_le
  exact hSmall.not_ge hg'

end PeriodicAcoustic.Class42
