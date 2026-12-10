import PeriodicAcoustic.Class39TransverseCoordinateTransport
import PeriodicAcoustic.Class37AxialSliceFourier

/-! Weighted transverse integration under the inverse product chart. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The transverse torus map in the unchanged lattice marking. -/
def transverseDisplacementMap (η : Fin 2 → TransverseCell → ℝ) (y : TransverseCell) :
    TransverseCell := fun j => y j + (η j y : UnitAddCircle)

theorem transversePoint_displacementMap (η : Fin 2 → TransverseCell → ℝ) (x : Cell) :
    transversePoint (displacementMap (transverseProductDisplacement η) x) =
      transverseDisplacementMap η (transversePoint x) := rfl

theorem displacementMap_transverseProduct_axialCirclePoint
    (η : Fin 2 → TransverseCell → ℝ) (s : UnitAddCircle) (y : TransverseCell) :
    displacementMap (transverseProductDisplacement η) (axialCirclePoint s y) =
      axialCirclePoint s (transverseDisplacementMap η y) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact transverseProductDisplacement_fixed_axial η _
  · rfl

private theorem continuous_transverseSection : Continuous (axialCirclePoint 0) := by
  apply continuous_pi
  intro j
  exact Fin.cases continuous_const (fun i => continuous_apply i) j

private theorem transversePoint_axialCirclePoint (s : UnitAddCircle) (y : TransverseCell) :
    transversePoint (axialCirclePoint s y) = y := by
  funext j
  rfl

theorem transverseDisplacementMap_continuous (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) :
    Continuous (transverseDisplacementMap η) := by
  have ht : Continuous transversePoint := continuous_pi fun j => continuous_apply j.succ
  exact ht.comp ((transverseProductDisplacement_smooth η hη).map_continuous.comp continuous_transverseSection)

theorem transverseDisplacementMap_leftInverse (η ζ : Fin 2 → TransverseCell → ℝ)
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η)) :
    Function.LeftInverse (transverseDisplacementMap ζ) (transverseDisplacementMap η) := by
  let χ := transverseProductDisplacement η
  let ψ := transverseProductDisplacement ζ
  have hback (x : Cell) : displacementMap ψ (displacementMap χ x) = x := by
    obtain ⟨v,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends,← displacementLift_descends,
      transverseProductDisplacement_leftInverse η ζ hl]
  intro y
  have h := congrArg transversePoint (hback (axialCirclePoint 0 y))
  simpa only [χ,ψ,transversePoint_displacementMap,transversePoint_axialCirclePoint] using h

theorem transverseDisplacementJacobian_continuous (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) :
    Continuous (fun y => |Matrix.det (transverseDisplacementMatrix η y)|) := by
  have h := (transverseProductDisplacement_smooth η hη).jacobian_continuous.comp continuous_transverseSection
  change Continuous (fun y => displacementJacobian (transverseProductDisplacement η) (axialCirclePoint 0 y)) at h
  simpa only [transverseProductDisplacement_jacobian,transversePoint_axialCirclePoint] using h

private theorem integral_transversePoint (g : TransverseCell → ℂ) (hg : Continuous g) :
    (∫ x : Cell, g (transversePoint x)) = ∫ y : TransverseCell, g y := by
  let h := transversePoint_measurePreserving
  have ha : AEStronglyMeasurable g (Measure.map transversePoint (volume : Measure Cell)) := by
    rw [h.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map h.measurable.aemeasurable ha,h.map_eq]

/-- The pushforward by the inverse transverse chart is integration
against the absolute determinant of the forward chart. -/
theorem integral_comp_inverse_transverseDisplacementMap
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (g : TransverseCell → ℂ) (hg : Continuous g) :
    (∫ y : TransverseCell, g (transverseDisplacementMap ζ y)) =
      ∫ y : TransverseCell, ((|Matrix.det (transverseDisplacementMatrix η y)| : ℝ) : ℂ)*g y := by
  let χ := transverseProductDisplacement η
  have hχ := transverseProductDisplacement_smooth η hη
  have hleft := transverseProductDisplacement_leftInverse η ζ hl
  have hright := transverseProductDisplacement_leftInverse ζ η hr
  have hback (y : TransverseCell) : transverseDisplacementMap ζ (transverseDisplacementMap η y) = y :=
    transverseDisplacementMap_leftInverse η ζ hl y
  have hJ := transverseDisplacementJacobian_continuous η hη
  calc
    _ = ∫ x : Cell, g (transverseDisplacementMap ζ (transversePoint x)) :=
      (integral_transversePoint _ (hg.comp (transverseDisplacementMap_continuous ζ hζ))).symm
    _ = ∫ x : Cell, ((|Matrix.det (transverseDisplacementMatrix η (transversePoint x))| : ℝ) : ℂ) *
        g (transversePoint x) := by
      have h := hχ.integral_substitution ⟨hleft.injective,hright.surjective⟩
        (fun x => g (transverseDisplacementMap ζ (transversePoint x)))
      simpa only [χ,transversePoint_displacementMap,hback,transverseProductDisplacement_jacobian] using h
    _ = _ := integral_transversePoint _ ((Complex.continuous_ofReal.comp hJ).mul hg)

end PeriodicAcoustic.Class39
