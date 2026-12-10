import PeriodicAcoustic.BlochGaugeUnitary
import PeriodicAcoustic.AlmostEveryPhase

/-! Transfer of the a.e. omission theorem to the normalized Bloch torus. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped Pointwise

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The chosen angular representative sends Haar-null concerns to a chart
where the law is absolutely continuous with respect to Euclidean volume. -/
theorem blochPhaseLift_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving blochPhaseLift (volume : Measure Cell) (volume : Measure Phase) := by
  let a : Phase := fun _ => -(1/2 : ℝ)
  let S : Set Phase := {y | ∀ i, y i ∈ Ioc (a i) (a i + 1)}
  have hS : MeasurableSet S := by
    change MeasurableSet {y : Phase | ∀ i, y i ∈ Ioc (a i) (a i + 1)}
    rw [show {y : Phase | ∀ i, y i ∈ Ioc (a i) (a i + 1)} =
      ⋂ i : Fin 3, (fun y : Phase => y i) ⁻¹' Ioc (a i) (a i + 1) from by ext y; simp]
    exact MeasurableSet.iInter (fun i : Fin 3 =>
      (measurable_pi_apply i) (measurableSet_Ioc (a := a i) (b := a i + 1)))
  let σ : Cell ≃ᵐ S := measurableEquivPiIoc a
  have hs : MeasurePreserving σ volume (Measure.comap Subtype.val (volume : Measure Phase)) :=
    measurePreserving_equivPiIoc a
  have hval : Measure.QuasiMeasurePreserving (Subtype.val : S → Phase)
      (Measure.comap Subtype.val (volume : Measure Phase)) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe hS]
    exact Measure.absolutelyContinuous_restrict
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure Phase)
    (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  exact hscale.comp (hval.comp hs.quasiMeasurePreserving)

/-- One omitting real phase gives omission almost everywhere on the
actual phase space of the L² Bloch transform. -/
theorem ae_blochPhaseLift_omitted (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (hmiss : ∃ k, ¬ Present A k E) :
    ∀ᵐ q : Cell ∂volume, ¬ Present A (blochPhaseLift q) E :=
  blochPhaseLift_quasiMeasurePreserving.ae (ae_omitting_phases A hA a ha hell E hmiss)

end PeriodicAcoustic
