import PeriodicAcoustic.AxialOpticalChart

/-! The high-energy optical chart for a layered channel. Writing
`r = q²/E` removes the unbounded energy from the chart's coefficients.
The principal coefficient after the chart is uniformly positive, and
the large spectral term is exactly proportional to that coefficient. -/

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace PeriodicAcoustic.Class41

def layeredEnergyWeight (B : ℝ → ℝ) (r : ℝ) (z : ℝ) : ℝ := 1-r*B z

theorem layeredEnergyWeight_bounds {B : ℝ → ℝ} {r Bmax : ℝ}
    (hr : 0 ≤ r) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hrmax : r*Bmax ≤ 1/2) (z : ℝ) :
    1/2 ≤ layeredEnergyWeight B r z ∧ layeredEnergyWeight B r z ≤ 1 := by
  have hhi := (mul_le_mul_of_nonneg_left (hBmax z) hr).trans hrmax
  have hlo := mul_nonneg hr (hB0 z)
  unfold layeredEnergyWeight
  constructor <;> linarith

theorem layeredEnergyWeight_periodic {B : ℝ → ℝ} (hB : Periodic B 1) (r : ℝ) :
    Periodic (layeredEnergyWeight B r) 1 := by
  intro z
  simp only [layeredEnergyWeight,hB z]

theorem layeredEnergyWeight_smooth {B : ℝ → ℝ} (hB : ContDiff ℝ ∞ B) (r : ℝ) :
    ContDiff ℝ ∞ (layeredEnergyWeight B r) :=
  contDiff_const.sub (contDiff_const.mul hB)

/-- The marked optical chart for a high-energy channel with parameter
`r=q²/E`. The unit-period lift is part of the chart interface. -/
def layeredEnergyOpticalChart (F B : ℝ → ℝ) (r : ℝ)
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hFper : Periodic F 1) (hBper : Periodic B 1)
    (hFpos : ∀ z, 0 < F z) (hWeight : ∀ z, 0 < layeredEnergyWeight B r z) :
    AxialOpticalChart (opticalJacobian F (layeredEnergyWeight B r)) :=
  axialOpticalChart F (layeredEnergyWeight B r) hF (layeredEnergyWeight_smooth hB r)
    hFpos hWeight hFper (layeredEnergyWeight_periodic hBper r)

/-- The bounds are independent of the channel parameter once
`r Bmax ≤ 1/2`. -/
theorem layeredEnergyOpticalLength_bounds (F B : ℝ → ℝ) {r Bmax Flo Fhi : ℝ}
    (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hr : 0 ≤ r) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hrmax : r*Bmax ≤ 1/2) :
    Real.sqrt ((1/2)/Fhi) ≤ opticalLength F (layeredEnergyWeight B r) ∧
      opticalLength F (layeredEnergyWeight B r) ≤ Real.sqrt (1/Flo) := by
  have hFpos z := hFlo.trans_le (hFbounds z).1
  have hFhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  have hW z := layeredEnergyWeight_bounds hr hB0 hBmax hrmax z
  let f := fun z => Real.sqrt (layeredEnergyWeight B r z / F z)
  have hc : Continuous f :=
    ((continuous_const.sub (continuous_const.mul hB)).div hF (fun z => (hFpos z).ne')).sqrt
  have hflo z : Real.sqrt ((1/2)/Fhi) ≤ f z := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (by norm_num) (hFpos z) (hFbounds z).2 |>.trans
      (div_le_div_of_nonneg_right (hW z).1 (hFpos z).le)
  have hfhi z : f z ≤ Real.sqrt (1/Flo) := by
    apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_right (hW z).2 (hFpos z).le).trans
      (div_le_div_of_nonneg_left zero_le_one hFlo (hFbounds z).1)
  have hilo := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 1 from zero_le_one)
    (intervalIntegrable_const (c := Real.sqrt ((1/2)/Fhi))) (hc.intervalIntegrable _ _)
    (fun z _ => hflo z)
  have hihi := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 1 from zero_le_one)
    (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := Real.sqrt (1/Flo)))
    (fun z _ => hfhi z)
  exact ⟨by simpa [opticalLength,f] using hilo,by simpa [opticalLength,f] using hihi⟩

/-- The transformed principal coefficient in the optical coordinate. -/
def layeredEnergyOpticalPrincipal (F : ℝ → ℝ) {J : ℝ → ℝ}
    (chart : AxialOpticalChart J) (ζ : ℝ) : ℝ :=
  F (chart.map.symm ζ) * J (chart.map.symm ζ)^2

theorem layeredEnergyOpticalPrincipal_eq (F B : ℝ → ℝ) (r : ℝ)
    (hFpos : ∀ z, 0 < F z) (hWeight : ∀ z, 0 < layeredEnergyWeight B r z)
    (chart : AxialOpticalChart (opticalJacobian F (layeredEnergyWeight B r))) (ζ : ℝ) :
    layeredEnergyOpticalPrincipal F chart ζ =
      layeredEnergyWeight B r (chart.map.symm ζ) / opticalLength F (layeredEnergyWeight B r)^2 :=
  opticalJacobian_balance F (layeredEnergyWeight B r) _ (hFpos _) (hWeight _)

theorem layeredEnergyOpticalPrincipal_bounds (F B : ℝ → ℝ) {r Bmax Flo Fhi : ℝ}
    (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hr : 0 ≤ r) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hrmax : r*Bmax ≤ 1/2)
    (chart : AxialOpticalChart (opticalJacobian F (layeredEnergyWeight B r))) (ζ : ℝ) :
    Flo/2 ≤ layeredEnergyOpticalPrincipal F chart ζ ∧
      layeredEnergyOpticalPrincipal F chart ζ ≤ 2*Fhi := by
  let z := chart.map.symm ζ
  let ℓ := opticalLength F (layeredEnergyWeight B r)
  have hFpos z := hFlo.trans_le (hFbounds z).1
  have hFhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  have hW z := layeredEnergyWeight_bounds hr hB0 hBmax hrmax z
  have hWpos z : 0 < layeredEnergyWeight B r z := (by norm_num : (0:ℝ) < 1/2).trans_le (hW z).1
  have hℓ : 0 < ℓ := opticalLength_pos F (layeredEnergyWeight B r) hF
    (continuous_const.sub (continuous_const.mul hB)) hFpos hWpos
  obtain ⟨hℓlo,hℓhi⟩ := layeredEnergyOpticalLength_bounds F B hF hB hFlo hFbounds hr hB0 hBmax hrmax
  have hlo : (1/2)/Fhi ≤ ℓ^2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (1/2)/Fhi)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hℓlo 2
  have hhi : ℓ^2 ≤ 1/Flo := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 1/Flo)]
    exact pow_le_pow_left₀ hℓ.le hℓhi 2
  rw [layeredEnergyOpticalPrincipal_eq F B r hFpos hWpos]
  change Flo/2 ≤ layeredEnergyWeight B r z / ℓ^2 ∧ layeredEnergyWeight B r z / ℓ^2 ≤ 2*Fhi
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hℓ)).2
    calc
      Flo/2*ℓ^2 ≤ Flo/2*(1/Flo) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = 1/2 := by field_simp
      _ ≤ _ := (hW z).1
  · apply (div_le_iff₀ (sq_pos_of_pos hℓ)).2
    calc
      _ ≤ 1 := (hW z).2
      _ = 2*Fhi*((1/2)/Fhi) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

/-- Exact cancellation of the large channel term by the transported
principal coefficient. The right side is independent of the position. -/
theorem layeredEnergyOptical_largeTerm_div (F B : ℝ → ℝ) {q E : ℝ} (hE : 0 < E)
    (hFpos : ∀ z, 0 < F z) (hWeight : ∀ z, 0 < layeredEnergyWeight B (q^2/E) z)
    (hF : Continuous F) (hB : Continuous B)
    (chart : AxialOpticalChart (opticalJacobian F (layeredEnergyWeight B (q^2/E)))) (ζ : ℝ) :
    (q^2*B (chart.map.symm ζ)-E) / layeredEnergyOpticalPrincipal F chart ζ =
      -E*opticalLength F (layeredEnergyWeight B (q^2/E))^2 := by
  let z := chart.map.symm ζ
  let ℓ := opticalLength F (layeredEnergyWeight B (q^2/E))
  have hℓ : 0 < ℓ := opticalLength_pos F (layeredEnergyWeight B (q^2/E)) hF
    (continuous_const.sub (continuous_const.mul hB)) hFpos hWeight
  have heq : q^2*B z-E = -E*layeredEnergyWeight B (q^2/E) z := by
    unfold layeredEnergyWeight
    field_simp
    all_goals ring
  rw [layeredEnergyOpticalPrincipal_eq F B (q^2/E) hFpos hWeight]
  change (q^2*B z-E) / (layeredEnergyWeight B (q^2/E) z / ℓ^2) = -E*ℓ^2
  rw [heq]
  field_simp [(hWeight z).ne',hℓ.ne']

end PeriodicAcoustic.Class41
