import PeriodicAcoustic.Class97HullMidpoint
import PeriodicAcoustic.Class97LiteralReflectionSlices

/-! A torus fixed point can be made fixed by the real affine lift used
by the hull classification, without altering any torus image. -/

open AddCircle UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.Class97

/-- Choose the affine displacement using a real representative of the
torus fixed point. Every point has the same image on the torus. -/
theorem class97Hull_fix_lift (T : HullMatrix) (b p : Fin 3 → ℝ)
    (hp : class97HullCell (class97HullSpatialLift T b p) = class97HullCell p) :
    ∃ b' : Fin 3 → ℝ, class97HullSpatialLift T b' p = p ∧
      ∀ x, class97HullCell (class97HullSpatialLift T b' x) =
        class97HullCell (class97HullSpatialLift T b x) := by
  let bp := p - class97HullSpatialLinear T *ᵥ p
  have hbp (i : Fin 3) : (bp i : UnitAddCircle) = (b i : UnitAddCircle) := by
    have hi := congrFun hp i
    change (((class97HullSpatialLinear T *ᵥ p) i + b i : ℝ) : UnitAddCircle) =
      (p i : UnitAddCircle) at hi
    rw [AddCircle.coe_add] at hi
    change ((p i - (class97HullSpatialLinear T *ᵥ p) i : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_sub, ← hi]
    abel
  refine ⟨bp, ?_, ?_⟩
  · funext i
    change (class97HullSpatialLinear T *ᵥ p) i + (p i - (class97HullSpatialLinear T *ᵥ p) i) = p i
    abel
  · intro x
    funext i
    change (((class97HullSpatialLinear T *ᵥ x) i + bp i : ℝ) : UnitAddCircle) =
      (((class97HullSpatialLinear T *ᵥ x) i + b i : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, AddCircle.coe_add, hbp]

/-- This is the literal no-reflection conclusion with the weakest needed
geometric inputs. The label map must preserve only the eight corners, and
the original affine action need have only a torus fixed point. -/
theorem graphLiteralField_noAffineReflection_from_corners :
    ∃ δ > (0 : ℝ), ∀ r, |r| < δ →
      ∀ (S T : HullMatrix) (b : Fin 3 → ℝ),
        S * T = 1 →
        (∀ v ∈ class97HullCorners, T *ᵥ v ∈ class97HullCorners) →
        T.det = -1 → T ≠ -1 →
        (∃ x, class97HullCell (class97HullSpatialLift T b x) = class97HullCell x) →
        ¬ ∀ x, fieldMatrix (graphLiteralField r) (class97HullCell (class97HullSpatialLift T b x)) =
          class97HullSpatialLinear T * fieldMatrix (graphLiteralField r) (class97HullCell x) *
            (class97HullSpatialLinear T)ᵀ := by
  obtain ⟨δ, hδ, hNoRef⟩ := graphLiteralField_noAffineReflection_from_hull
  refine ⟨δ, hδ, fun r hr S T b hInv hCorners hDet hNot hFixed hCov => ?_⟩
  obtain ⟨x, hx⟩ := hFixed
  obtain ⟨b', hb', hSame⟩ := class97Hull_fix_lift T b x hx
  apply hNoRef r hr S T b' hInv (class97Hull_edges_preserved_of_corners S T hInv hCorners)
    hDet hNot ⟨x, hb'⟩
  intro y
  rw [hSame]
  exact hCov y

end PeriodicAcoustic.Class97
