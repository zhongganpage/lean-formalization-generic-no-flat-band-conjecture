import PeriodicAcoustic.Class24PhaseLattice

/-! The real phase selected by the determinant-corrected average
has a uniform lower bound on every normalized diagonal entry. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class24

/-- A strict average count below one guarantees a single real phase
whose entire lattice avoids the diagonal sublevel set. -/
theorem exists_phase_avoiding_sublevel (p : ℝ) (hp : 0 < p)
    (L : Phase →ₗ[ℝ] Phase) (hL : LinearMap.det L ≠ 0)
    (F : Phase → ℂ) (hF : Measurable F) (s : ℝ)
    (hV : ENNReal.ofReal (|(LinearMap.det L)⁻¹|) * volume {z | ‖F z‖ < s} <
      (ENNReal.ofReal p)^3) :
    ∃ r ∈ phaseBox p, ∀ n : Index, s ≤ ‖F (L (r + latticeShift p n))‖ := by
  let Z : Set Phase := {z | ‖F z‖ < s}
  let f : Phase → ℝ≥0∞ := Z.indicator (fun _ => 1)
  have hZ : MeasurableSet Z := measurableSet_lt hF.norm measurable_const
  have hf : Measurable f := measurable_const.indicator hZ
  have hDm : Measurable L := (LinearMap.continuous_on_pi L).measurable
  have hMeas : Measurable (fun r : Phase => ∑' n : Index, f (L (r + latticeShift p n))) :=
    Measurable.tsum fun n => hf.comp (hDm.comp (measurable_id.add measurable_const))
  by_contra! hBad
  have hLower (r : Phase) (hr : r ∈ phaseBox p) :
      (1 : ℝ≥0∞) ≤ ∑' n : Index, f (L (r + latticeShift p n)) := by
    obtain ⟨n, hn⟩ := hBad r hr
    have hz : L (r + latticeShift p n) ∈ Z := hn
    have hOne : f (L (r + latticeShift p n)) = 1 := Set.indicator_of_mem hz _
    rw [← hOne]
    exact ENNReal.le_tsum n
  have hInt := setLIntegral_mono (μ := (volume : Measure Phase)) hMeas hLower
  have hOne : (∫⁻ _ in phaseBox p, (1 : ℝ≥0∞)) = (ENNReal.ofReal p)^3 := by
    simp [volume_phaseBox]
  rw [hOne, lintegral_phaseLattice_linear_eq p hp L hL f hf] at hInt
  have hfInt : (∫⁻ z, f z) = volume Z := by
    simp [f, hZ]
  rw [hfInt] at hInt
  exact hV.not_ge hInt

/-- A quadratic sublevel volume bound yields the exact square-root
determinant gap. The constant depends only on the sublevel bound and
the unscaled phase period. -/
theorem exists_phase_gap_of_quadratic_sublevel (p C : ℝ) (hp : 0 < p) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (L : Phase →ₗ[ℝ] Phase) (_ : 0 < LinearMap.det L)
        (F : Phase → ℂ) (_ : Measurable F),
        volume {z | ‖F z‖ < c * Real.sqrt (LinearMap.det L)} ≤
            ENNReal.ofReal (C * (c * Real.sqrt (LinearMap.det L))^2) →
          ∃ r ∈ phaseBox p, ∀ n : Index,
            c * Real.sqrt (LinearMap.det L) ≤ ‖F (L (r + latticeShift p n))‖ := by
  let c := Real.sqrt (p^3/(2*(1+C)))
  have hD : 0 < (2 : ℝ) * (1+C) := by positivity
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (pow_pos hp _) hD)
  have hc2 : c^2 = p^3/(2*(1+C)) := Real.sq_sqrt (div_nonneg (pow_nonneg hp.le _) hD.le)
  have hCgap : C*c^2 < p^3 := by
    rw [hc2]
    have hcp : 0 < p^3 := pow_pos hp _
    have hratio : C/(1+C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      _ = (C/(1+C))*(p^3/2) := by
        field_simp [show 1+C ≠ 0 by positivity]
      _ ≤ 1*(p^3/2) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ < p^3 := by linarith
  refine ⟨c,hc,fun L hd F hF hV => ?_⟩
  apply exists_phase_avoiding_sublevel p hp L hd.ne' F hF
  have hInv : 0 ≤ ENNReal.ofReal (|(LinearMap.det L)⁻¹|) := bot_le
  refine (mul_le_mul_of_nonneg_left hV hInv).trans_lt ?_
  rw [abs_of_pos (inv_pos.mpr hd), ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le),
    ← ENNReal.ofReal_pow hp.le]
  apply (ENNReal.ofReal_lt_ofReal_iff (pow_pos hp _)).mpr
  rw [mul_pow, Real.sq_sqrt hd.le]
  have hcancel : (LinearMap.det L)⁻¹ * (C * (c^2 * LinearMap.det L)) = C * c^2 := by
    field_simp [hd.ne']
  exact hcancel.trans_lt hCgap

theorem sqrt_scaled_det (L : Phase →ₗ[ℝ] Phase) (h d : ℝ) (hh : 0 ≤ h)
    (hL : LinearMap.det L = h^3 * d) :
    Real.sqrt (LinearMap.det L) = h * Real.sqrt h * Real.sqrt d := by
  rw [hL, Real.sqrt_mul (pow_nonneg hh _), show h^3 = h^2 * h by ring,
    Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]

end PeriodicAcoustic.Class24
