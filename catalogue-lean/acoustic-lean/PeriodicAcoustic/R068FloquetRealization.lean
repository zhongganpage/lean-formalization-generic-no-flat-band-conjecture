import PeriodicAcoustic.R068RiccatiConcavity

/-! A positive Riccati representative gives the reciprocal physical Floquet multiplier. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Remark068

def riccatiBlochWave (σ : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ x in (0:ℝ)..t, r x / σ))

/-- The exact scalar second-order equation and multiplier of the Riccati wave. -/
theorem riccatiBlochWave_spec {σ : ℝ} (hσ : 0 < σ) {V r : ℝ → ℝ}
    (hr : PositivePeriodicRiccati σ V r) :
    (∀ t, 0 < riccatiBlochWave σ r t) ∧
    (∀ t, HasDerivAt (deriv (riccatiBlochWave σ r))
      (V t * riccatiBlochWave σ r t / σ^2) t) ∧
    (∀ t, riccatiBlochWave σ r (t+1) =
      Real.exp (-riccatiExponent r / σ) * riccatiBlochWave σ r t) := by
  have hrC : Continuous r := continuous_iff_continuousAt.mpr fun t => (hr.hasDeriv t).continuousAt
  let a (t : ℝ) := r t / σ
  have ha : Continuous a := hrC.div_const σ
  have hap : Function.Periodic a 1 := fun t => by simp only [a,hr.periodic t]
  let u := riccatiBlochWave σ r
  have hU (t : ℝ) : HasDerivAt u (u t * -a t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).neg.exp
  have hda (t : ℝ) : HasDerivAt a (((r t^2 - V t) / σ) / σ) t := (hr.hasDeriv t).div_const _
  have hU' : deriv u = fun t => u t * -a t := funext fun t => (hU t).deriv
  refine ⟨fun _ => Real.exp_pos _, fun t => ?_, fun t => ?_⟩
  · change HasDerivAt (deriv u) (V t * u t / σ^2) t
    rw [hU']
    have hh := (hU t).mul (hda t).neg
    have he : u t * -a t * -a t + u t * -((r t^2 - V t)/σ/σ) =
        V t * u t / σ^2 := by
      dsimp only [a]
      field_simp [hσ.ne']
      ring
    exact he ▸ hh
  · have he : (∫ x in (0:ℝ)..t+1, a x) = (∫ x in (0:ℝ)..t, a x) + ∫ x in (0:ℝ)..1, a x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable 0 t)
        (ha.intervalIntegrable t (t+1))]
      congr 1
      simpa only [zero_add] using hap.intervalIntegral_add_eq t 0
    change Real.exp (-(∫ x in (0:ℝ)..t+1, a x)) =
      Real.exp (-riccatiExponent r / σ) * Real.exp (-(∫ x in (0:ℝ)..t, a x))
    rw [he, neg_add, Real.exp_add, mul_comm]
    congr 1
    rw [show (∫ x in (0:ℝ)..1, a x) = riccatiExponent r / σ by
      simp only [a,riccatiExponent,intervalIntegral.integral_div] ]
    rw [neg_div]


end PeriodicAcoustic.Remark068
