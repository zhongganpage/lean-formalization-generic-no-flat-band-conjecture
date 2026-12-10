import PeriodicAcoustic.R079CommonAction
import PeriodicAcoustic.R079Binomial

/-! Equivalence of common actions and weighted pushforward laws on a compact range. -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace PeriodicAcoustic.Remark079

/-- The two coefficient profiles can have distinct parameter spaces and
distinct total masses. Equality of the action determines the total mass as
well as the rest of the weighted law. -/
theorem common_angularActions_iff_weightedLaw {X : Set ℝ} [CompactSpace X]
    {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    (μ : Measure V) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : V → X) (b : W → X) (ha : Measurable a) (hb : Measurable b) :
    (∀ η u : ℝ, (∫ v, Real.sqrt (η^2 + (a v : ℝ)*u^2) ∂μ) =
      (∫ w, Real.sqrt (η^2 + (b w : ℝ)*u^2) ∂ν)) ↔ Measure.map a μ = Measure.map b ν := by
  constructor
  · intro hEq
    have hcompact : IsCompact (Set.range fun x : X => ‖(x : ℝ)‖) :=
      isCompact_range (continuous_norm.comp continuous_subtype_val)
    obtain ⟨r,hr⟩ := hcompact.bddAbove
    let M : ℝ≥0 := ⟨max 1 r, zero_le_one.trans (le_max_left 1 r)⟩
    have hM : 0 < M := by
      exact_mod_cast (show (0 : ℝ) < max 1 r from zero_lt_one.trans_le (le_max_left 1 r))
    have hbound (x : X) : ‖(x : ℝ)‖ ≤ (M : ℝ) :=
      (hr ⟨x,rfl⟩).trans (le_max_right 1 r)
    have hmoment := moments_eq_of_angularActions_eq μ ν
      (fun v => (a v : ℝ)) (fun w => (b w : ℝ))
      (measurable_subtype_coe.comp ha) (measurable_subtype_coe.comp hb) hM
      (fun v => hbound (a v)) (fun w => hbound (b w))
      (fun u => by simpa only [one_pow] using hEq 1 u)
    have : IsFiniteMeasure (Measure.map a μ) := μ.isFiniteMeasure_map a
    have : IsFiniteMeasure (Measure.map b ν) := ν.isFiniteMeasure_map b
    apply measure_eq_of_moments_eq
    intro n
    have hin : Measurable (fun x : X => (x : ℝ)^n) := measurable_subtype_coe.pow_const n
    rw [integral_map ha.aemeasurable hin.aestronglyMeasurable,
      integral_map hb.aemeasurable hin.aestronglyMeasurable]
    exact hmoment n
  · intro hLaw η u
    let f (x : X) := Real.sqrt (η^2 + (x : ℝ)*u^2)
    have hf : Continuous f := by dsimp only [f]; fun_prop
    calc
      _ = ∫ x, f x ∂(Measure.map a μ) := (integral_map ha.aemeasurable hf.measurable.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂(Measure.map b ν) := by rw [hLaw]
      _ = _ := integral_map hb.aemeasurable hf.measurable.aestronglyMeasurable


end PeriodicAcoustic.Remark079
