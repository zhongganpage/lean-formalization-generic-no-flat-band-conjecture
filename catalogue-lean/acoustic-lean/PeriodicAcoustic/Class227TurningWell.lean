import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! The scalar turning-well floor used in the Class 227 exterior estimate. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace PeriodicAcoustic

/-- Completing the square on one full angular interval gives the literal
turning-well floor. The boundary term vanishes since the sine is zero at
the endpoints. -/
theorem turningWell_interval_floor (a R : ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hcont : Continuous f') :
    (Real.sqrt a * Real.sqrt (R / 2) - a / 4) * (∫ t in (0 : ℝ)..2*Real.pi, f t ^ 2) ≤
      ∫ t in (0 : ℝ)..2*Real.pi, a * f' t ^ 2 + R * (1 - Real.cos t) * f t ^ 2 := by
  let p := Real.sqrt a
  let q := Real.sqrt (R / 2)
  let μ := p * q
  let mass (t : ℝ) := f t ^ 2
  let energy (t : ℝ) := a * f' t ^ 2 + R * (1 - Real.cos t) * f t ^ 2
  let term (t : ℝ) := Real.cos t * f t ^ 2 + 2 * Real.sin t * f t * f' t
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hmass : Continuous mass := hfc.pow 2
  have henergy : Continuous energy := by dsimp [energy]; fun_prop
  have hterm : Continuous term := by dsimp [term]; fun_prop
  have hderiv (t : ℝ) : HasDerivAt (fun s => Real.sin s * f s ^ 2) (term t) t := by
    have hEq : term t = Real.cos t * f t ^ 2 +
        Real.sin t * (((2 : ℕ) : ℝ) * f t ^ (2-1 : ℕ) * f' t) := by
      norm_num [term]
      ring
    rw [hEq]
    exact (Real.hasDerivAt_sin t).mul ((hf t).pow 2)
  have hterm0 : (∫ t in (0 : ℝ)..2*Real.pi, term t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hterm.intervalIntegrable _ _)]
    simp
  have hp : p^2 = a := Real.sq_sqrt ha
  have hq : q^2 = R/2 := Real.sq_sqrt (by positivity)
  have hpoint (t : ℝ) : 0 ≤ energy t - (μ - a/4) * mass t + μ * term t := by
    calc
      0 ≤ (p * f' t + q * Real.sin t * f t)^2 +
          (q * (1 - Real.cos t) - p/2)^2 * mass t := by
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by
        have htrig := Real.sin_sq_add_cos_sq t
        dsimp only [mass,energy,term,μ]
        linear_combination (f' t ^ 2 + f t ^ 2 / 4) * hp +
          (2 * (1 - Real.cos t) * f t ^ 2) * hq + q^2*f t^2 * htrig
  have hI := intervalIntegral.integral_mono_on (μ := volume)
    (by positivity : (0 : ℝ) ≤ 2*Real.pi)
    (f := fun _ => 0)
    (g := fun t => energy t - (μ-a/4)*mass t + μ*term t)
    (intervalIntegrable_const)
    (((henergy.sub (hmass.const_mul _)).add (hterm.const_mul _)).intervalIntegrable _ _)
    (fun t _ => hpoint t)
  rw [intervalIntegral.integral_add (f := fun t => energy t - (μ-a/4)*mass t)
      (g := fun t => μ*term t)
      ((henergy.sub (hmass.const_mul _)).intervalIntegrable _ _)
      ((hterm.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := energy) (g := fun t => (μ-a/4)*mass t)
      (henergy.intervalIntegrable _ _) ((hmass.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hterm0] at hI
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hI
  exact sub_nonneg.mp hI

/-- The literal constants of the angular exterior estimate in Class 227. -/
theorem class227_turningWell_interval_floor (R : ℝ) (hR : 120 ≤ R)
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hcont : Continuous f') :
    (Real.sqrt 120 / 5 - 1 / 50) * (∫ t in (0 : ℝ)..2*Real.pi, f t ^ 2) ≤
      ∫ t in (0 : ℝ)..2*Real.pi,
        (2/25 : ℝ) * f' t ^ 2 + R * (1 - Real.cos t) * f t ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hprod : Real.sqrt (2/25) * Real.sqrt (R/2) = Real.sqrt R / 5 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2/25 : ℝ)),
      Real.sq_sqrt (by positivity : 0 ≤ R/2), Real.sq_sqrt hR0]
    ring
  have hMass : 0 ≤ ∫ t in (0 : ℝ)..2*Real.pi, f t ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (Real.sqrt (2/25) * Real.sqrt (R/2) - (2/25)/4) *
        (∫ t in (0 : ℝ)..2*Real.pi, f t ^ 2) := by
      rw [hprod]
      apply mul_le_mul_of_nonneg_right _ hMass
      linarith only [Real.sqrt_le_sqrt hR]
    _ ≤ _ := turningWell_interval_floor (2/25) R (by norm_num) hR0 f f' hf hcont

theorem class227_exterior_turningWell_margin : (104/25 : ℝ) < 2+Real.sqrt 120/5-1/50 := by
  have hs : (109/10 : ℝ) < Real.sqrt 120 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 120)]
    norm_num
  linarith only [hs]


end PeriodicAcoustic
