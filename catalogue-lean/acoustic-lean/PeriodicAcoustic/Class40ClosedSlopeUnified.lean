import PeriodicAcoustic.Class40RationalConsequences
import PeriodicAcoustic.Class40SlopeDichotomy

/-! The marked-cover and irrational stationary branches reduce the full
closed-slope statements to the same physical stability argument. -/

noncomputable section

open Function Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Only the irrational stationary branch remains as a premise here.
The rational alternative uses the exact finite marked cover. -/
theorem closedSlopeHighEnergyStability_of_stationary_irrational
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r*
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hIrr : (∃ i : Fin 2, Irrational (c i)) → StationarySlopeHighEnergyStability C c) :
    ClosedSlopeHighEnergyStability G c ψ := by
  rcases rationalSlope_or_exists_irrational c with ⟨q,hq,b,hb⟩ | h
  · rw [hb]
    exact rationalClosedSlopeHighEnergyStability_of_transverse_product_chart η ζ hη hζ hl hr
      G C hCsym hG hc₀ hC q hq b hp hs
  · exact closedSlopeHighEnergyStability_of_transverse_product_chart η ζ hη hζ hl hr
      G C hCsym hG c hp hs (hIrr h)

/-- Complete physical conclusions of the chart reduction, conditional
on the irrational stationary high-energy estimate. -/
theorem closedSlope_stability_and_finiteExceptions_of_stationary_irrational
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r*
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hIrr : (∃ i : Fin 2, Irrational (c i)) → StationarySlopeHighEnergyStability C c)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x) :
    (NoFlatOn (closedSlopeField α G c ψ) univ →
      ∃ ε > 0, ∀ p : Cell → ℝ, SmoothPeriodicScalar (fun x => (p x : ℂ)) →
        AxialDerivativesBounded 4 ε p → NoFlatOn (closedSlopeField (α+p) G c ψ) univ) ∧
    (∀ l : ℝ, 0 < l →
      {R ∈ Ici l | ∃ E, Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E}.Finite) ∧
    (∀ a : ℝ, 0 < a → (∀ x, a < α x) →
      {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (closedSlopeField (fun x => a+t*(α x-a)) G c ψ) E}.Finite) := by
  have hGnonneg (y : TransverseCell) (v : TransversePhase) :
      0 ≤ ∑ i, ∑ j, G y i j*(v i*v j) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hGpos y v hv).le
  have hThin := uniformTransverseThinBand_of_product_chart η ζ hη hζ hl hr G hGc hGsym hGnonneg
    C hCsym hc₀ hC hG
  have hHigh := closedSlopeHighEnergyStability_of_stationary_irrational η ζ hη hζ hl hr
    G C hCsym hG hc₀ hC c hp hs hIrr
  exact closedSlope_stability_and_finiteExceptions_of_highEnergy G hGc hGsym hGpos hThin
    c hp hs hHigh α hα hαpos

end PeriodicAcoustic.Class40

