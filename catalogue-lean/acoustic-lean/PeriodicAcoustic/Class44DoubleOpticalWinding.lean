import PeriodicAcoustic.Class44DoubleOptical
import PeriodicAcoustic.Class39OpticalFourierSlices
import PeriodicAcoustic.Class41FastOpticalProfiles

/-! The two fixed optical coordinate changes commute on the wound
principal difference and its axial product-rule correction. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The axial normalized coefficient commutes with transport in the
first transverse coordinate. -/
theorem firstOpticalTransport_axialOpticalTransportedProfile
    {j Jx : ℝ → ℝ} {Ct : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement Ct J) (Cx : AxialOpticalChart Jx)
    (hJ : ∀ y : Phase, J (torusProjection y) = j (y 0)) (u : Cell → ℝ) :
    firstOpticalTransport Cx (axialOpticalTransportedProfile D.ψ J u) =
      axialOpticalTransportedProfile D.ψ J (firstOpticalTransport Cx u) := by
  funext x
  obtain ⟨s,_,hs⟩ := AddCircle.eq_coe_Ico (x 0)
  let y := transversePoint x
  have hx : x = axialCirclePoint (s : UnitAddCircle) y := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact hs.symm
  rw [hx]
  change axialOpticalTransportedProfile D.ψ J u
      (axialCirclePoint (s : UnitAddCircle) ![firstOpticalInversePoint Cx (y 0),y 1]) =
    axialOpticalTransportedProfile D.ψ J (firstOpticalTransport Cx u)
      (axialCirclePoint (s : UnitAddCircle) y)
  rw [axialOpticalTransportedProfile_slice D hJ, axialOpticalTransportedProfile_slice D hJ]
  rfl

/-- The axial product-rule correction commutes with transport in the
first transverse coordinate when the half-density depends on the axial
coordinate alone. -/
theorem firstOpticalTransport_axialDensityCorrection
    {J : ℝ → ℝ} (C : AxialOpticalChart J) (a f : Cell → ℝ)
    (hf : DependsOnlyOnAxial f) :
    firstOpticalTransport C (axialDensityCorrection a f) =
      axialDensityCorrection (firstOpticalTransport C a) f := by
  funext x
  let y : Cell := ![x 0,firstOpticalInversePoint C (x 1),x 2]
  have hy : y 0 = x 0 := rfl
  change axialDensityCorrection a f y = axialDensityCorrection (firstOpticalTransport C a) f x
  rw [axialDensityCorrection, axialDensityCorrection, realCoordinateDeriv_firstOpticalTransport C a 0 (by decide)]
  change (realCoordinateDeriv 0 a y * realCoordinateDeriv 0 f y +
      a y * realCoordinateDeriv 0 (realCoordinateDeriv 0 f) y) / f y =
    (realCoordinateDeriv 0 a y * realCoordinateDeriv 0 f x +
      a y * realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x) / f x
  rw [hf y x hy, (hf.realCoordinateDeriv 0) y x hy,
    ((hf.realCoordinateDeriv 0).realCoordinateDeriv 0) y x hy]

/-- In the double optical chart, both normalized differences are first
transverse transports of literal Cartesian windings of fixed smooth
fast profiles with zero independent fast mean. -/
theorem exists_doubleOpticalWinding_fastProfiles
    {Jx : ℝ → ℝ} (Cx : AxialOpticalChart Jx)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity D.ψ J
    ∃ βA βU : UnitAddTorus (Fin 4) → ℝ,
      ContDiff ℝ ∞ (βA ∘ fastTorusProjection) ∧
      ContDiff ℝ ∞ (βU ∘ fastTorusProjection) ∧
      (∀ x : Cell, (∫ u : UnitAddCircle, βA (fastCirclePoint x u)) = 0) ∧
      (∀ x : Cell, (∫ u : UnitAddCircle, βU (fastCirclePoint x u)) = 0) ∧
      ∀ N : ℕ,
        let ρ := firstOpticalTransport Cx (fun x : Cell => β (fastCirclePoint x (N • x 1)))
        let d := axialOpticalTransportedProfile D.ψ J ρ
        firstOpticalTransport Cx (fun x : Cell => βA (fastCirclePoint x (N • x 1))) = d ∧
        firstOpticalTransport Cx (fun x : Cell => βU (fastCirclePoint x (N • x 1))) =
          axialDensityCorrection d f := by
  dsimp only
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity D.ψ J
  let A := opticalFastProfile D.ψ J β
  let U := fastDensityCorrection A f
  have hjper : Function.Periodic j 1 := opticalJacobian_periodic _ _ hper (fun _ => rfl)
  have hJ : ∀ y : Phase, J (torusProjection y) = j (y 0) := axialProfile_lift j hjper
  have hf : DependsOnlyOnAxial f := axialOpticalHalfDensity_axial D hJ hjper
  obtain ⟨hA,hU,hMA,hMU,h⟩ := fixedAxialOptical_normalized_fastProfiles a₀ ha₀ hper hpos β hβ hMean
  refine ⟨A,U,hA,hU,hMA,hMU,fun N => ?_⟩
  obtain ⟨hAN,hUN⟩ := h N
  have hA' : firstOpticalTransport Cx (fun x : Cell => A (fastCirclePoint x (N • x 1))) =
      axialOpticalTransportedProfile D.ψ J
        (firstOpticalTransport Cx (fun x : Cell => β (fastCirclePoint x (N • x 1)))) :=
    (congrArg (firstOpticalTransport Cx) hAN).trans
      (firstOpticalTransport_axialOpticalTransportedProfile D Cx hJ _)
  refine ⟨hA',?_⟩
  apply (congrArg (firstOpticalTransport Cx) hUN).trans
  rw [firstOpticalTransport_axialDensityCorrection Cx _ f hf,
    firstOpticalTransport_axialOpticalTransportedProfile D Cx hJ]

end PeriodicAcoustic.Class44

