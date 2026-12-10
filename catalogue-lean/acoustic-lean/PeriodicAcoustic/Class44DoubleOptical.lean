import PeriodicAcoustic.Class44OpticalFibre
import PeriodicAcoustic.Class39OpticalFixedPotential
import PeriodicAcoustic.Class41LayeredAxialOptical

/-! The fixed axial chart after the first transverse optical chart.
The stationary transverse potential passes unchanged through axial normalization. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

theorem firstOpticalTransport_smooth {j : ℝ → ℝ} (C : AxialOpticalChart j)
    {u : Cell → ℝ} (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    SmoothPeriodicScalar (fun x => (firstOpticalTransport C u x : ℂ)) := by
  simpa only [firstOpticalTransport_eq_productPullback] using
    transverseTransportedAxialProfile_smooth (firstOpticalInverseDisplacement C)
      (firstOpticalInverseDisplacement_smooth C) hu

theorem firstOpticalTransport_separated {j : ℝ → ℝ} (C : AxialOpticalChart j)
    (a₀ : ℝ → ℝ) (hper : Function.Periodic a₀ 1) (a₁ : UnitAddCircle → ℝ) (u : Cell → ℝ) :
    firstOpticalTransport C ((fun x => a₁ (x 2)) * axialProfile a₀ + u) =
      (fun x => a₁ (x 2)) * axialProfile a₀ + firstOpticalTransport C u := by
  funext x
  have hlift (y : Cell) : axialProfile a₀ y = hper.lift (y 0) := by
    obtain ⟨Y,rfl⟩ := torusProjection_quotient.surjective y
    rw [axialProfile_lift a₀ hper]
    exact (hper.lift_coe (Y 0)).symm
  have hx : axialProfile a₀ (![x 0, firstOpticalInversePoint C (x 1), x 2] : Cell) =
      axialProfile a₀ x := by
    rw [hlift, hlift]
    rfl
  change a₁ (x 2) * axialProfile a₀ ![x 0, firstOpticalInversePoint C (x 1), x 2] +
      u ![x 0, firstOpticalInversePoint C (x 1), x 2] =
    a₁ (x 2) * axialProfile a₀ x + u ![x 0, firstOpticalInversePoint C (x 1), x 2]
  rw [hx]

/-- The original real fibre is exactly equivalent to that in the two optical
coordinates with separated axial correction and a fixed transverse potential. -/
theorem exists_firstTransverse_and_axialOptical_present_iff
    (d B F : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle))) (hdpos : ∀ x, 0 < d x)
    (hB : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle))) (hF : Continuous F)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (ha₀pos : ∀ t, 0 < a₀ t) :
    let C := firstTransverseOpticalChart d hd hdpos
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper ha₀pos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity D.ψ J
    ∃ (Vx : UnitAddCircle → ℝ), Continuous Vx ∧
      ∃ hW : BoundedPotential (fun x : Cell => B (x 2)*Vx (x 1)),
        (∀ r u, axialL2Projection r (potentialOperator (fun x : Cell => B (x 2)*Vx (x 1)) hW u) =
          potentialOperator (fun x : Cell => B (x 2)*Vx (x 1)) hW (axialL2Projection r u)) ∧
        ∀ (α : Cell → ℝ), SmoothPeriodicScalar (fun x => (α x : ℂ)) →
          let a := axialOpticalTransportedProfile D.ψ J (firstOpticalTransport C α)
          let V := axialDensityCorrection a f
          ∃ hV : BoundedPotential V, ∀ (k : Phase) (E : ℝ),
            Present (stationaryField α (productTransverseMatrix d B F) 0) k E ↔
              PresentWithPotential (stationaryField a (firstOpticalLayeredMatrix d B F) 0)
                (potentialOperator V hV+potentialOperator (fun x : Cell => B (x 2)*Vx (x 1)) hW) k E := by
  dsimp only
  let C := firstTransverseOpticalChart d hd hdpos
  obtain ⟨Vx,hVx,hW,hComm,hTrans⟩ := exists_firstOptical_present_iff_layeredPotential d B F hd hdpos hB hF
  refine ⟨Vx,hVx,hW,hComm,?_⟩
  intro α hα
  let G := firstOpticalLayeredMatrix d B F
  let W (x : Cell) := B (x 2)*Vx (x 1)
  have hBc : Continuous B :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hB.continuous
  have hG (i j : Fin 2) : Continuous (fun y => G y i j) :=
    layeredTransverseMatrix_continuous _ _ _
      (hBc.const_mul (layeredOpticalStrength d)) continuous_const hF i j
  have hWt : TransverseFunction W := by
    intro x y h
    simp only [W, h 1 (by decide), h 2 (by decide)]
  obtain ⟨hV,hAxial⟩ := fixedAxialOptical_presentWithPotential_iff a₀ ha₀ hper ha₀pos
    (firstOpticalTransport C α) (firstOpticalTransport_smooth C hα) G hG
    (layeredTransverseMatrix_symmetric _ _ _) W hW hWt
  refine ⟨hV,fun k E => ?_⟩
  exact (hTrans α (Complex.continuous_re.comp hα.continuous) k E).trans (hAxial k E)

end PeriodicAcoustic.Class44

