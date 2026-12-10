import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod

/-! The integer-mean shear in Class 197 is a measure-preserving return flow. -/

noncomputable section

open MeasureTheory Filter

namespace PeriodicAcoustic.Class197

def axialShearFlow (b : ℝ → ℝ) (s : ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (x.1+s,x.2.1+(∫ t in x.1..x.1+s,b t),x.2.2)

theorem axialShearFlow_zero (b : ℝ → ℝ) (x : ℝ × (ℝ × ℝ)) : axialShearFlow b 0 x = x := by
  rcases x with ⟨t,y,z⟩
  simp [axialShearFlow]

theorem axialShearFlow_add (b : ℝ → ℝ) (hb : Continuous b) (s t : ℝ) (x : ℝ × (ℝ × ℝ)) :
    axialShearFlow b (s+t) x = axialShearFlow b s (axialShearFlow b t x) := by
  rcases x with ⟨r,y,z⟩
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hb.intervalIntegrable (μ := (volume : Measure ℝ)) r (r+t))
    (hb.intervalIntegrable (μ := (volume : Measure ℝ)) (r+t) (r+t+s))
  simp only [axialShearFlow]
  rw [show r+(s+t) = r+t+s by ring,←hh,←add_assoc]

theorem axialShearFlow_integer_return (b : ℝ → ℝ) (hb : Function.Periodic b 1) (b₀ : ℤ)
    (hMean : (∫ t in (0:ℝ)..1,b t) = (b₀ : ℝ)) (x : ℝ × (ℝ × ℝ)) :
    axialShearFlow b 1 x = x+((1:ℝ),(b₀ : ℝ),0) := by
  have hh := hb.intervalIntegral_add_eq x.1 0
  rw [zero_add,hMean] at hh
  change (x.1+1,x.2.1+(∫ t in x.1..x.1+1,b t),x.2.2) =
    (x.1+1,x.2.1+(b₀ : ℝ),x.2.2+0)
  rw [hh,add_zero]

private theorem continuous_shear_integral (b : ℝ → ℝ) (hb : Continuous b) (s : ℝ) :
    Continuous (fun x : ℝ => ∫ t in x..x+s,b t) := by
  have hc : Continuous (fun x : ℝ => ∫ t in (0:ℝ)..x,b t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 x)
      hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt).continuousAt
  have hEq : (fun x : ℝ => ∫ t in x..x+s,b t) =
      fun x => (∫ t in (0:ℝ)..x+s,b t)-(∫ t in (0:ℝ)..x,b t) := by
    funext x
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable (μ := (volume : Measure ℝ)) 0 x)
      (hb.intervalIntegrable (μ := (volume : Measure ℝ)) x (x+s))
    linarith only [hh]
  rw [hEq]
  have hShift : Continuous (fun x : ℝ => x+s) := continuous_id.add continuous_const
  exact (hc.comp hShift).sub hc

theorem axialShearFlow_measurePreserving (b : ℝ → ℝ) (hb : Continuous b) (s : ℝ) :
    MeasurePreserving (axialShearFlow b s)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) := by
  let shift (t : ℝ) : ℝ × ℝ := ((∫ a in t..t+s,b a), 0)
  have hc : Continuous shift := (continuous_shear_integral b hb s).prodMk continuous_const
  let μ : Measure ℝ := volume
  have hp (t : ℝ) : MeasurePreserving (fun yz : ℝ × ℝ => yz+shift t) (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_add_right μ (shift t).1).prod (measurePreserving_add_right μ (shift t).2)
  have hEq : axialShearFlow b s = fun x => (x.1+s,x.2+shift x.1) := by
    funext x
    rcases x with ⟨r,y,z⟩
    simp [axialShearFlow,shift]
  rw [hEq]
  exact (measurePreserving_add_right μ s).skew_product (g := fun t yz => yz+shift t)
    (measurable_snd.add (hc.measurable.comp measurable_fst)) (Eventually.of_forall fun t => (hp t).map_eq)

end PeriodicAcoustic.Class197
