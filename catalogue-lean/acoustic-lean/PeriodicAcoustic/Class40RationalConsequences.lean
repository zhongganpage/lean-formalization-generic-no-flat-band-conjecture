import PeriodicAcoustic.Class40RationalHighEnergy
import PeriodicAcoustic.Class40ClosedSlopeConsequences

/-! The exact rational-cover high-energy comparison therefore yields
all-energy stability and both exceptional-parameter conclusions. -/

noncomputable section

open Function Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The high-energy hypothesis holds for every positive smooth axial
profile in a fixed marked rational-slope chart. -/
theorem rationalClosedSlopeHighEnergyStability_of_transverse_product_chart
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
    (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    ClosedSlopeHighEnergyStability G (rationalSlope q b) ψ := by
  intro α hα ha
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hαc.continuousOn
  obtain ⟨B,hB,hBudget⟩ := exists_axialDerivativesBounded_of_smooth hα 4
  exact exists_highEnergy_smallError_noFlatOn_of_rational_closedSlope_chart
    η ζ hη hζ hl hr G C hCsym hG hc₀ hC q hq b hp hs α hα (ha x₀) hB
    (fun x => hmin (mem_univ x)) hBudget

/-- Closed rational slopes of Class 40 have all-energy stability about
each no-flat anchor, at most finitely many exceptional transverse scales
above each positive lower bound, and finitely many exceptional points on
the entire compact axial interpolation. -/
theorem rationalClosedSlope_stability_and_finiteExceptions_of_transverse_product_chart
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
    (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x) :
    let c := rationalSlope q b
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
  have hHigh := rationalClosedSlopeHighEnergyStability_of_transverse_product_chart η ζ hη hζ hl hr G
    C hCsym hG hc₀ hC q hq b hp hs
  exact closedSlope_stability_and_finiteExceptions_of_highEnergy G hGc hGsym hGpos hThin
    (rationalSlope q b) hp hs hHigh α hα hαpos

end PeriodicAcoustic.Class40

