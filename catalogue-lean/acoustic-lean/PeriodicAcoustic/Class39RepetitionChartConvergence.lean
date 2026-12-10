import PeriodicAcoustic.Class39RepetitionFourier
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A fixed transverse change of variables becomes a fixed continuous
weight. Uniform centered repetition convergence then applies to the
profile and to its axial derivative with the same weight. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class39

local instance repetitionChartCircleHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance repetitionChartCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

private theorem repetition_hasDerivAt_integral (F F' : ℝ → C(UnitAddTorus d, ℂ))
    {B : ℝ} (hB : ∀ t y, ‖F' t y‖ ≤ B)
    (hd : ∀ t y, HasDerivAt (fun s : ℝ => F s y) (F' t y) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, F s y) (∫ y, F' t y) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => F s y) (F' := fun s y => F' s y) (s := univ)
    univ_mem (Eventually.of_forall fun s => (F s).continuous.aestronglyMeasurable)
    ((F t).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (F' t).continuous.aestronglyMeasurable
    (Eventually.of_forall fun y s _ => hB s y) (integrable_const B)
    (Eventually.of_forall fun y s _ => hd s y)).2

private def chartCenteredTest {X : Type*} (Ψ : UnitAddTorus d → UnitAddTorus d)
    (F : X → C(UnitAddTorus d, ℂ)) (v : C(UnitAddTorus d, ℂ)) (j : ℕ) (t : X) : ℂ :=
  ∫ y, v y * (F t (j • Ψ y) - ∫ x, F t x)

private theorem chartCenteredTest_eq {X : Type*}
    (Φ Ψ : UnitAddTorus d → UnitAddTorus d) (hΦ : Continuous Φ) (hl : Function.LeftInverse Φ Ψ)
    (ρ v : C(UnitAddTorus d, ℂ))
    (hsub : ∀ g : C(UnitAddTorus d, ℂ), (∫ y, g (Ψ y)) = ∫ y, ρ y * g y)
    (F : X → C(UnitAddTorus d, ℂ)) (j : ℕ) (t : X) :
    chartCenteredTest Ψ F v j t = ∫ y, (ρ y * v (Φ y)) * (F t (j • y) - ∫ x, F t x) := by
  let g : C(UnitAddTorus d, ℂ) := ⟨fun y => v (Φ y) * (F t (j • y) - ∫ x, F t x),
    (v.continuous.comp hΦ).mul (((F t).continuous.comp (continuous_nsmul j)).sub continuous_const)⟩
  have he (y : UnitAddTorus d) : g (Ψ y) = v y * (F t (j • Ψ y) - ∫ x, F t x) := by
    change v (Φ (Ψ y)) * _ = _
    rw [hl y]
  simpa only [he,chartCenteredTest,g,ContinuousMap.coe_mk,mul_assoc] using hsub g

/-- After a fixed change of variables with continuous Jacobian weight, the
limit of the centered modal test is zero uniformly over the given family.
The centering uses Haar measure in the original transverse coordinates. -/
theorem chartWeightedRepetition_uniform {X : Type*}
    (Φ Ψ : UnitAddTorus d → UnitAddTorus d) (hΦ : Continuous Φ) (hl : Function.LeftInverse Φ Ψ)
    (ρ v : C(UnitAddTorus d, ℂ))
    (hsub : ∀ g : C(UnitAddTorus d, ℂ), (∫ y, g (Ψ y)) = ∫ y, ρ y * g y)
    (F : X → C(UnitAddTorus d, ℂ)) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ t y, ‖F t y‖ ≤ B) :
    TendstoUniformly (fun (j : ℕ) t => ∫ y, v y * (F t (j • Ψ y) - ∫ x, F t x)) 0 atTop := by
  let w : C(UnitAddTorus d, ℂ) := ⟨fun y => ρ y * v (Φ y),ρ.continuous.mul (v.continuous.comp hΦ)⟩
  have h := weightedRepetition_uniform F hB hF w
  have he (j : ℕ) (t : X) : chartCenteredTest Ψ F v j t =
      ∫ y, w y * (F t (j • y) - ∫ x, F t x) :=
    chartCenteredTest_eq Φ Ψ hΦ hl ρ v hsub F j t
  have heq : chartCenteredTest Ψ F v =
      fun j t => ∫ y, w y * (F t (j • y) - ∫ x, F t x) := funext fun j => funext (he j)
  change TendstoUniformly (chartCenteredTest Ψ F v) 0 atTop
  rw [heq]
  exact h

private theorem chartCenteredTest_hasDerivAt (Ψ : UnitAddTorus d → UnitAddTorus d) (hΨ : Continuous Ψ)
    (F F' : ℝ → C(UnitAddTorus d, ℂ)) {B : ℝ} (hF' : ∀ t y, ‖F' t y‖ ≤ B)
    (hd : ∀ t y, HasDerivAt (fun s : ℝ => F s y) (F' t y) t)
    (v : C(UnitAddTorus d, ℂ)) (j : ℕ) (t : ℝ) :
    HasDerivAt (chartCenteredTest Ψ F v j) (chartCenteredTest Ψ F' v j t) t := by
  let H (s : ℝ) (y : UnitAddTorus d) := v y * (F s (j • Ψ y) - ∫ x, F s x)
  let H' (s : ℝ) (y : UnitAddTorus d) := v y * (F' s (j • Ψ y) - ∫ x, F' s x)
  have hH (s : ℝ) : Continuous (H s) :=
    v.continuous.mul (((F s).continuous.comp ((continuous_nsmul j).comp hΨ)).sub continuous_const)
  have hH' (s : ℝ) : Continuous (H' s) :=
    v.continuous.mul (((F' s).continuous.comp ((continuous_nsmul j).comp hΨ)).sub continuous_const)
  have hHD (s : ℝ) (y : UnitAddTorus d) : HasDerivAt (fun r : ℝ => H r y) (H' s y) s :=
    ((hd s (j • Ψ y)).sub (repetition_hasDerivAt_integral F F' hF' hd s)).const_mul (v y)
  have hbound (s : ℝ) (y : UnitAddTorus d) : ‖H' s y‖ ≤ ‖v‖ * (2 * B) := by
    have hmean : ‖∫ x, F' s x‖ ≤ B := by
      simpa only [probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := volume) (Eventually.of_forall (hF' s)))
    change ‖v y * (F' s (j • Ψ y) - ∫ x, F' s x)‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul (v.norm_coe_le_norm y) (norm_sub_le _ _ |>.trans ?_) (norm_nonneg _) (norm_nonneg _)
    linarith only [hmean,hF' s (j • Ψ y)]
  exact repetition_hasDerivAt_integral (fun s => ⟨H s,hH s⟩) (fun s => ⟨H' s,hH' s⟩) hbound hHD t

/-- The corresponding centered modal test tends to zero in axial `C¹`,
provided the profile and its actual pointwise axial derivative are bounded. -/
theorem chartWeightedRepetition_uniform_C1
    (Φ Ψ : UnitAddTorus d → UnitAddTorus d) (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (hl : Function.LeftInverse Φ Ψ) (ρ v : C(UnitAddTorus d, ℂ))
    (hsub : ∀ g : C(UnitAddTorus d, ℂ), (∫ y, g (Ψ y)) = ∫ y, ρ y * g y)
    (F F' : ℝ → C(UnitAddTorus d, ℂ)) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hF : ∀ t y, ‖F t y‖ ≤ B) (hF' : ∀ t y, ‖F' t y‖ ≤ B')
    (hd : ∀ t y, HasDerivAt (fun s : ℝ => F s y) (F' t y) t) :
    TendstoUniformly (fun (j : ℕ) t => ∫ y, v y * (F t (j • Ψ y) - ∫ x, F t x)) 0 atTop ∧
      TendstoUniformly (fun (j : ℕ) t => deriv
        (fun s : ℝ => ∫ y, v y * (F s (j • Ψ y) - ∫ x, F s x)) t) 0 atTop := by
  refine ⟨chartWeightedRepetition_uniform Φ Ψ hΦ hl ρ v hsub F hB hF,?_⟩
  have he (j : ℕ) (t : ℝ) : deriv (chartCenteredTest Ψ F v j) t = chartCenteredTest Ψ F' v j t :=
    (chartCenteredTest_hasDerivAt Ψ hΨ F F' hF' hd v j t).deriv
  change TendstoUniformly (fun j t => deriv (chartCenteredTest Ψ F v j) t) 0 atTop
  simp_rw [he]
  exact chartWeightedRepetition_uniform Φ Ψ hΦ hl ρ v hsub F' hB' hF'

end PeriodicAcoustic.Class39
