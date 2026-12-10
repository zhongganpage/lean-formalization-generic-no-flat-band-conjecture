import PeriodicAcoustic.Class20AxialRiccatiFactorization
import PeriodicAcoustic.Class20PeriodicFirstOrder

/-! Construct the periodic primitive of the centered Riccati root and
apply the two-factor identity to its exponential gauge. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

/-- The axial average over the unit period. -/
def axialRiccatiMean (r : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, r t

/-- Primitive of the centered axial root, normalized to vanish at zero. -/
def axialRiccatiPrimitive (r : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in 0..t, r s-axialRiccatiMean r

theorem axialRiccatiPrimitive_hasDerivAt (r : ℝ → ℂ) (hr : Continuous r) (t : ℝ) :
    HasDerivAt (axialRiccatiPrimitive r) (r t-axialRiccatiMean r) t := by
  have hc : Continuous (fun s => r s-axialRiccatiMean r) := hr.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem axialRiccatiPrimitive_periodic (r : ℝ → ℂ) (hr : Continuous r)
    (hp : Function.Periodic r 1) : Function.Periodic (axialRiccatiPrimitive r) 1 := by
  let f (s : ℝ) := r s-axialRiccatiMean r
  have hf : Continuous f := hr.sub continuous_const
  have hpF : Function.Periodic f 1 := fun t => by
    change r (t+1)-axialRiccatiMean r = r t-axialRiccatiMean r
    rw [hp t]
  have hMean : (∫ s in (0 : ℝ)..1, f s) = 0 := by
    rw [show f = (fun s => r s-axialRiccatiMean r) from rfl,
      intervalIntegral.integral_sub (hr.intervalIntegrable 0 1) intervalIntegrable_const]
    simp [axialRiccatiMean]
  intro t
  change (∫ s in 0..t+1, f s) = ∫ s in 0..t, f s
  have hPeriod : (∫ s in t..t+1, f s) = 0 := by
    exact (by simpa only [zero_add] using hpF.intervalIntegral_add_eq t 0 :
      (∫ s in t..t+1, f s) = ∫ s in (0 : ℝ)..1, f s).trans hMean
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t (t+1))
  rw [hPeriod,add_zero] at he
  exact he.symm

/-- The gauge used in the source factorization preserves periodic
boundary conditions and never vanishes. -/
def axialRiccatiGauge (h : ℝ) (r : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-axialRiccatiPrimitive r t/(h : ℂ))

theorem axialRiccatiGauge_periodic (h : ℝ) (r : ℝ → ℂ) (hr : Continuous r)
    (hp : Function.Periodic r 1) : Function.Periodic (axialRiccatiGauge h r) 1 :=
  fun t => congrArg (fun z : ℂ => Complex.exp (-z/(h : ℂ))) (axialRiccatiPrimitive_periodic r hr hp t)

theorem axialRiccatiGauge_ne_zero (h : ℝ) (r : ℝ → ℂ) (t : ℝ) :
    axialRiccatiGauge h r t ≠ 0 := Complex.exp_ne_zero _

/-- The exact scalar layered pencil acting on a gauged function. The
right axial factor has a constant coefficient. -/
theorem axialRiccati_periodicGauge_factorization {h : ℝ} (hh : h ≠ 0)
    (α : ℂ) (r q u : ℝ → ℂ) (hr : Differentiable ℝ r) (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hRic : ∀ t, (r t)^2-(h : ℂ)*deriv r t = q t)
    (t : ℝ) :
    axialFirstOrder h (fun _ => α) (axialFirstOrder h (fun _ => α)
      (fun s => axialRiccatiGauge h r s*u s)) t + q t*(axialRiccatiGauge h r t*u t) =
    axialRiccatiGauge h r t * axialFirstOrder h (fun s => α+Complex.I*(2*r s-axialRiccatiMean r))
      (axialFirstOrder h (fun _ => α-Complex.I*axialRiccatiMean r) u) t := by
  let mean := axialRiccatiMean r
  let a (s : ℝ) := α+Complex.I*(r s-mean)
  let g := axialRiccatiGauge h r
  have hConj (v : ℝ → ℂ) (hv : Differentiable ℝ v) :
      axialFirstOrder h (fun _ => α) (fun s => g s*v s) =
        (fun s => g s*axialFirstOrder h a v s) := by
    funext s
    exact axialFirstOrder_exponential_conjugation hh α (axialRiccatiPrimitive r) v s
      (axialRiccatiPrimitive_hasDerivAt r hr.continuous s) (hv s).hasDerivAt
  have ha : Differentiable ℝ a :=
    ((hr.sub_const mean).const_mul Complex.I).const_add α
  have hAu : Differentiable ℝ (axialFirstOrder h a u) :=
    (hu₂.const_mul _).add (ha.mul hu)
  change axialFirstOrder h (fun _ => α) (axialFirstOrder h (fun _ => α)
    (fun s => g s*u s)) t + q t*(g t*u t) = _
  rw [hConj u hu,hConj _ hAu]
  calc
    _ = g t*(axialFirstOrder h a (axialFirstOrder h a u) t+q t*u t) := by ring
    _ = _ := congrArg (g t * ·)
      (axialRiccati_factorization h α mean (q t) r u t
        (hr t).hasDerivAt (hu t).hasDerivAt (hu₂ t).hasDerivAt (hRic t))

end PeriodicAcoustic.Class20