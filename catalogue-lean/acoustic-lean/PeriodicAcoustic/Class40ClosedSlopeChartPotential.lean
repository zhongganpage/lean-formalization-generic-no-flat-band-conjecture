import PeriodicAcoustic.Class40ClosedSlopeChartWeighted
import PeriodicAcoustic.Class40ClosedSlopeDensity

/-! Full marked closed-slope and transverse-coordinate reduction to a
constant transverse principal matrix with one fixed scalar potential. -/

noncomputable section

open Function Set UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The single transported scalar potential works for all axial
profiles, phases, and energies in the fixed chart. -/
theorem exists_closedSlopeTransverseChart_present_iff_fixedPotential
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r*
      transverseDisplacementMatrix η y j r) = C i j)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    ∃ (V : Cell → ℝ) (hV : BoundedPotential V), Continuous V ∧ TransverseFunction V ∧
      (∀ m u, axialL2Projection m (potentialOperator V hV u) =
        potentialOperator V hV (axialL2Projection m u)) ∧
      ∀ (α : Cell → ℝ), Continuous α → ∀ (k : Phase) (E : ℝ),
        Present (closedSlopeField α G c ψ) k E ↔
          PresentWithPotential (stationaryField (closedChartTransportedProfile ζ ψ c α) (fun _ => C) c)
            (potentialOperator V hV) k E := by
  let f := transverseDensityFactor ζ
  obtain ⟨hpos,hf⟩ := transverseDensityFactor_positive_smooth η ζ hη hζ hr
  let V := constantDensityPotential (paddedTransverseMatrix 0 C) f
  have hVc : Continuous V := constantDensityPotential_continuous _ f hf hpos
  have hVt : TransverseFunction V := constantDensityPotential_transverse _ (transverseDensityFactor_transverse ζ)
  let hV := continuous_boundedPotential hVc
  refine ⟨V,hV,hVc,hVt,transversePotential_commutes_axial V hV hVt,?_⟩
  intro α hα k E
  obtain ⟨hρ,hWeighted⟩ := closedSlopeTransverseChart_present_iff_weighted η ζ hη hζ hl hr α G C hG c hp hψ
  have ha := closedChartTransportedProfile_continuous ζ hζ hψ c hα
  exact (hWeighted E k).trans (stationarySlope_transverseDensity_present_iff_fixedPotential
    _ ha C hCsym c f hf (transverseDensityFactor_transverse ζ) hpos _ hρ
    (fun x => (transverseDensityFactor_sq ζ x).symm) k E)

/-- Perturbing the original axial profile transports exactly the same
perturbation by composition. -/
theorem closedChartTransportedProfile_add (ζ : Fin 2 → TransverseCell → ℝ) (ψ : Cell → ℝ)
    (c : TransversePhase) (α p : Cell → ℝ) :
    closedChartTransportedProfile ζ ψ c (α+p) =
      closedChartTransportedProfile ζ ψ c α + closedChartTransportedProfile ζ ψ c p := rfl

end PeriodicAcoustic.Class40

