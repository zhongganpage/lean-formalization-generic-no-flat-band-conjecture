import PeriodicAcoustic.Class45OriginalCoordinateTransport
import PeriodicAcoustic.Class39OpticalDerivativeBounds
import PeriodicAcoustic.Class37LayeredNoFlat

/-! Fixed axial optical normalization after the volume-one marked
transverse shear of Class 45. -/

noncomputable section

open Function MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class39 Class43

private theorem real_axialDeriv_transversePullback (η : Fin 2 → TransverseCell → ℝ)
    (g : Cell → ℝ) :
    realCoordinateDeriv 0 (g ∘ displacementMap (transverseProductDisplacement η)) =
      (realCoordinateDeriv 0 g) ∘ displacementMap (transverseProductDisplacement η) := by
  funext x
  simp only [realCoordinateDeriv, Function.comp_apply, transverseProductDisplacement_axial_translate]

/-- The marked transverse pullback preserves every axial derivative
pointwise, with the same translation of the evaluation point. -/
theorem iterate_real_axialDeriv_transversePullback (η : Fin 2 → TransverseCell → ℝ)
    (g : Cell → ℝ) (j : ℕ) :
    (realCoordinateDeriv 0)^[j] (g ∘ displacementMap (transverseProductDisplacement η)) =
      ((realCoordinateDeriv 0)^[j] g) ∘ displacementMap (transverseProductDisplacement η) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      real_axialDeriv_transversePullback]

/-- The same bound, in particular through order four, holds in the
original and tilted coordinates for a surjective marked transverse map. -/
theorem axialDerivativesBounded_transversePullback_iff (η : Fin 2 → TransverseCell → ℝ)
    (hη : Function.Surjective (displacementMap (transverseProductDisplacement η)))
    (g : Cell → ℝ) (K : ℕ) (B : ℝ) :
    AxialDerivativesBounded K B (g ∘ displacementMap (transverseProductDisplacement η)) ↔
      AxialDerivativesBounded K B g := by
  constructor
  · intro h j hj x
    obtain ⟨y,rfl⟩ := hη x
    simpa only [iterate_real_axialDeriv_transversePullback, Function.comp_apply] using h j hj y
  · intro h j hj x
    rw [iterate_real_axialDeriv_transversePullback]
    exact h j hj _

private theorem continuous_circle_profile_of_smooth (d : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun z : ℝ => d (z : UnitAddCircle))) : Continuous d :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hd.continuous

/-- The composition of the marked triangular shear and the fixed axial
optical chart preserves every real phase and energy. The transformed
mixed transverse block is the same constant-tilt block and the new
zero-order term is exactly the axial half-density correction. -/
theorem exists_preliminaryTilt_axialOptical_present_iff
    (D J F : UnitAddCircle → ℝ) (hD : Continuous D)
    (hJ : ContDiff ℝ ∞ (fun z : ℝ => J (z : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle))) (hFpos : ∀ z, 0 < F z)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) :
    let c := layeredMeanSlope J F
    let B := layeredPerpendicularConductivity D J F
    let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let Jt := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity Ch.ψ Jt
    ∃ (η ζ : Fin 2 → TransverseCell → ℝ),
      (∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) ∧
      (∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection)) ∧
      Function.LeftInverse (displacementMap (transverseProductDisplacement ζ))
        (displacementMap (transverseProductDisplacement η)) ∧
      Function.RightInverse (displacementMap (transverseProductDisplacement ζ))
        (displacementMap (transverseProductDisplacement η)) ∧
      (∀ x, displacementMap (transverseProductDisplacement η) x 0 = x 0 ∧
        displacementMap (transverseProductDisplacement η) x 2 = x 2) ∧
      ∀ (α : Cell → ℝ), SmoothPeriodicScalar (fun x => (α x : ℂ)) →
        let a := axialOpticalTransportedProfile Ch.ψ Jt α
        let V := axialDensityCorrection a f
        ∃ hV : BoundedPotential V, ∀ k E,
          Present (originalMixedLayeredField η D J F α) k E ↔
            PresentWithPotential (tiltedLayeredField a B F c) (potentialOperator V hV) k E := by
  dsimp only
  obtain ⟨η,ζ,hη,hζ,hl,hr,hfixed,hPresent,_⟩ := exists_preliminaryTilt_present_iff D J F hJ hF hFpos
  let c := layeredMeanSlope J F
  let B := layeredPerpendicularConductivity D J F
  let G := layeredTransverseMatrix (fun z => B z+c^2*F z) (fun z => c*F z) F
  have hJc := continuous_circle_profile_of_smooth J hJ
  have hFc := continuous_circle_profile_of_smooth F hF
  have hBc : Continuous B := hD.sub ((hJc.pow 2).div hFc (fun z => (hFpos z).ne'))
  have hGc (i j : Fin 2) : Continuous (fun y => G y i j) :=
    layeredTransverseMatrix_continuous _ _ _ (hBc.add (hFc.const_mul _)) (hFc.const_mul _) hFc i j
  have hGs : ∀ y i j, G y i j = G y j i := layeredTransverseMatrix_symmetric _ _ _
  refine ⟨η,ζ,hη,hζ,hl,hr,hfixed,?_⟩
  intro α hα
  obtain ⟨hV,hAxial⟩ := fixedAxialOptical_present_iff a₀ ha₀ hper hpos α hα G hGc hGs
  exact ⟨hV,fun k E => (hPresent α k E).trans (hAxial k E)⟩

end PeriodicAcoustic.Class45

