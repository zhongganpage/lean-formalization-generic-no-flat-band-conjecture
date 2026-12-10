import PeriodicAcoustic.Class45OriginalAxialNormalization

/-! The compensated winding in the original mixed coordinates, with an
error prescribed before the preliminary transverse shear. -/

noncomputable section

open Function Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class39 Class43

/-- The original profile as a function of `(t,x,z)`. The marked sheared
first coordinate is used in both the slow and compensated fast slots. -/
def originalCompensatedAxialProfile (η : Fin 2 → TransverseCell → ℝ)
    (a₀ : UnitAddCircle → ℝ) (a₁ : TransverseCell → ℝ) (β : TransverseFastCell → ℝ)
    (N M : ℕ) (k : ℤ) (q : Cell → ℝ) (x : Cell) : ℝ :=
  let X := displacementMap (transverseProductDisplacement η) x 1
  a₀ (x 0)*a₁ ![x 2,M • x 2] +
    β (transverseFastPoint ![x 0,X,x 2] ![N • X+k • x 2,M • x 2]) + q x

/-- The sheared error is the original error evaluated using the inverse
chart. Pulling the sheared profile back recovers the literal source
winding including its prescribed error. -/
theorem originalMixedLayeredField_compensated (η ζ : Fin 2 → TransverseCell → ℝ)
    (hl : Function.LeftInverse (displacementMap (transverseProductDisplacement ζ))
      (displacementMap (transverseProductDisplacement η)))
    (hLast : ∀ x, displacementMap (transverseProductDisplacement η) x 2 = x 2)
    (D J F a₀ : UnitAddCircle → ℝ) (a₁ : TransverseCell → ℝ) (β : TransverseFastCell → ℝ)
    (N M : ℕ) (k : ℤ) (q : Cell → ℝ) :
    originalMixedLayeredField η D J F
      (tiltedCompensatedAxialProfile a₀ a₁ β N M k (transverseTransportedAxialProfile ζ q)) =
      stationaryField (originalCompensatedAxialProfile η a₀ a₁ β N M k q)
        (layeredTransverseMatrix D J F) 0 := by
  unfold originalMixedLayeredField
  congr 1
  funext x
  rw [Function.comp_apply, tiltedCompensatedAxialProfile_pullback η hLast]
  change _ + q (displacementMap (transverseProductDisplacement ζ)
    (displacementMap (transverseProductDisplacement η) x)) = _
  rw [hl x]
  rfl

/-- A smooth original error remains smooth after the shear and keeps its
axial derivative bound at every order. -/
theorem transverseTransportedAxialProfile_preserves_error (η ζ : Fin 2 → TransverseCell → ℝ)
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (displacementMap (transverseProductDisplacement ζ))
      (displacementMap (transverseProductDisplacement η)))
    (q : Cell → ℝ) (hq : SmoothPeriodicScalar (fun x => (q x : ℂ))) :
    SmoothPeriodicScalar (fun x => (transverseTransportedAxialProfile ζ q x : ℂ)) ∧
      ∀ K R, AxialDerivativesBounded K R (transverseTransportedAxialProfile ζ q) ↔
        AxialDerivativesBounded K R q :=
  ⟨transverseTransportedAxialProfile_smooth ζ hζ hq,
    fun K R => axialDerivativesBounded_transversePullback_iff ζ hl.surjective q K R⟩

/-- A single marked shear transfers omissions for every pair of
winding rates, compensating integer and original-coordinate error. -/
theorem exists_preliminaryTilt_compensated_noFlatOn_iff
    (D J F : UnitAddCircle → ℝ)
    (hJ : ContDiff ℝ ∞ (fun z : ℝ => J (z : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) :
    let B := layeredPerpendicularConductivity D J F
    let c := layeredMeanSlope J F
    ∃ (η ζ : Fin 2 → TransverseCell → ℝ),
      (∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) ∧
      (∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection)) ∧
      Function.LeftInverse (displacementMap (transverseProductDisplacement ζ))
        (displacementMap (transverseProductDisplacement η)) ∧
      Function.RightInverse (displacementMap (transverseProductDisplacement ζ))
        (displacementMap (transverseProductDisplacement η)) ∧
      (∀ x, displacementMap (transverseProductDisplacement η) x 0 = x 0 ∧
        displacementMap (transverseProductDisplacement η) x 2 = x 2) ∧
      ∀ (a₀ : UnitAddCircle → ℝ) (a₁ : TransverseCell → ℝ) (β : TransverseFastCell → ℝ)
        (N M : ℕ) (k : ℤ) (q : Cell → ℝ) (I : Set ℝ),
        NoFlatOn (stationaryField (originalCompensatedAxialProfile η a₀ a₁ β N M k q)
          (layeredTransverseMatrix D J F) 0) I ↔
        NoFlatOn (tiltedLayeredField
          (tiltedCompensatedAxialProfile a₀ a₁ β N M k (transverseTransportedAxialProfile ζ q))
          B F c) I := by
  dsimp only
  obtain ⟨η,ζ,hη,hζ,hl,hr,hfix,_,h⟩ := exists_preliminaryTilt_present_iff D J F hJ hF hFpos
  refine ⟨η,ζ,hη,hζ,hl,hr,hfix,?_⟩
  intro a₀ a₁ β N M k q I
  rw [← originalMixedLayeredField_compensated η ζ hl (fun x => (hfix x).2)]
  exact h _ _

end PeriodicAcoustic.Class45

