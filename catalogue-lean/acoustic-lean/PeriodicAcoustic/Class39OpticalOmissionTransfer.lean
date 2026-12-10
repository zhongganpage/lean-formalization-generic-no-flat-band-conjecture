import PeriodicAcoustic.Class39OpticalCoordinate

/-! A real omitted fibre in the fixed optical coordinates gives an omitted
fibre at the same marked phase in the original coordinates. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem eventually_noFlatOn_of_fixedAxialOptical_omission
    {ι : Type*} (l : Filter ι)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (hGsym : ∀ y i j, G y i j = G y j i)
    (I : Set ℝ) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let A (i : ι) := stationaryField (axialOpticalTransportedProfile D.ψ J (α i)) G 0
    let f := axialOpticalHalfDensity D.ψ J
    let U (i : ι) := axialDensityCorrection (axialOpticalTransportedProfile D.ψ J (α i)) f
    ∀ hU : ∀ i, BoundedPotential (U i),
      (∀ᶠ i in l, ∀ E ∈ I, ∃ k : Phase, ¬ PresentWithPotential (A i) (potentialOperator (U i) (hU i)) k E) →
      ∀ᶠ i in l, NoFlatOn (stationaryField (α i) G 0) I := by
  dsimp only
  intro hU homit
  filter_upwards [homit] with i hi
  intro E hE
  obtain ⟨k,hk⟩ := hi E hE
  obtain ⟨hUi,hOptical⟩ := fixedAxialOptical_present_iff a₀ ha₀ hper hpos (α i) (hα i) G hG hGsym
  exact ⟨k,fun h => hk ((hOptical k E).mp h)⟩

end PeriodicAcoustic.Class39
