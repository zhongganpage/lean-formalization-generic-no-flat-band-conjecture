import PeriodicAcoustic.PeriodicShearProfile
import PeriodicAcoustic.DisplacementDifferential

/-! The mean layered drift is exactly the constant slope left by a
periodic transverse shear. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped ContDiff Interval

namespace PeriodicAcoustic.Class70

def layeredMeanDrift (a : UnitAddCircle → ℝ) (v : UnitAddCircle → Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  ∫ t : ℝ in 0..1, v (t : UnitAddCircle) j / a (t : UnitAddCircle)

theorem exists_layeredDriftShear (a : UnitAddCircle → ℝ) (v : UnitAddCircle → Fin 2 → ℝ)
    (ha : ∀ t, a t ≠ 0)
    (haS : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle)))
    (hvS : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => v (t : UnitAddCircle) j)) :
    ∃ ψ : Fin 2 → UnitAddCircle → ℝ,
      (∀ j, ContDiff ℝ ∞ (fun t : ℝ => ψ j (t : UnitAddCircle))) ∧
      ∀ j (x : Cell), realCoordinateDeriv 0 (fun y : Cell => ψ j (y 0)) x =
        layeredMeanDrift a v j-v (x 0) j/a (x 0) := by
  let b (j : Fin 2) (t : ℝ) := v (t : UnitAddCircle) j / a (t : UnitAddCircle)
  have hb (j : Fin 2) : ContDiff ℝ ∞ (b j) := (hvS j).div haS (fun t => ha t)
  have hP (j : Fin 2) : Function.Periodic (fun t : ℝ => layeredMeanDrift a v j-b j t) 1 := by
    intro t
    simp only [b,AddCircle.coe_add_period]
  have hMean (j : Fin 2) : (∫ t : ℝ in 0..1, layeredMeanDrift a v j-b j t) = 0 := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      ((hb j).continuous.intervalIntegrable 0 1)]
    simp [layeredMeanDrift,b]
  have he (j : Fin 2) : ∃ p : ℝ → ℝ, Function.Periodic p 1 ∧ ContDiff ℝ ∞ p ∧
      ∀ t, HasDerivAt p (layeredMeanDrift a v j-b j t) t :=
    exists_smooth_periodic_primitive _ (contDiff_const.sub (hb j)) (hP j) (hMean j)
  choose p hp hpS hpD using he
  refine ⟨fun j => (hp j).lift,fun j => ?_,fun j x => ?_⟩
  · simpa only [Function.Periodic.lift_coe] using hpS j
  · obtain ⟨z,rfl⟩ := torusProjection_quotient.surjective x
    have h : HasDerivAt (fun t : ℝ => p j (z 0+t)) (layeredMeanDrift a v j-b j (z 0)) 0 := by
      have h₀ : HasDerivAt (fun t : ℝ => z 0+t) 1 0 := (hasDerivAt_id 0).const_add _
      simpa only [Function.comp_def,add_zero,mul_one] using (hpD j (z 0+0)).comp 0 h₀
    unfold realCoordinateDeriv
    have hPath : (fun t : ℝ => (hp j).lift ((torusProjection z+coordinateShift 0 t) 0)) =
        fun t : ℝ => p j (z 0+t) := by
      funext t
      simp only [Pi.add_apply,torusProjection,coordinateShift,Pi.single_eq_same,← AddCircle.coe_add,
        Function.Periodic.lift_coe]
    rw [hPath]
    exact h.deriv

end PeriodicAcoustic.Class70
