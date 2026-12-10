import PeriodicAcoustic.Class40ClosedSlopeUnified
import PeriodicAcoustic.Class40IrrationalHighEnergy

/-! The verified closed-slope high-energy theorem and its all-energy
stability and finite-exception conclusions. -/

noncomputable section

open Function Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The source high-energy statement for every marked closed slope. -/
theorem closedSlopeHighEnergyStability_of_admissible_transverse_chart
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
    (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    ClosedSlopeHighEnergyStability G c ψ :=
  closedSlopeHighEnergyStability_of_stationary_irrational η ζ hη hζ hl hr G C hCsym hG
    hc₀ hC c hp hs (stationarySlopeHighEnergyStability_of_irrational C hCsym hc₀ hC c)

/-- The Class 40 stability and both finite-exception statements hold
for every fixed closed slope and admissible transverse chart. -/
theorem closedSlope_stability_and_finiteExceptions_of_admissible_transverse_chart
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
  have hHigh := closedSlopeHighEnergyStability_of_admissible_transverse_chart η ζ hη hζ hl hr
    G C hCsym hG hc₀ hC c hp hs
  exact closedSlope_stability_and_finiteExceptions_of_highEnergy G hGc hGsym hGpos hThin
    c hp hs hHigh α hα hαpos


/-- The local high-energy estimates yield one common cutoff over any
compact set of positive transverse strengths. -/
theorem closedSlope_uniform_highEnergy_transverseScale_on_compact
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : TransversePhase) (ψ : Cell → ℝ)
    (hHigh : ClosedSlopeHighEnergyStability G c ψ)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ M : ℝ, ∀ R ∈ K, NoFlatOn (closedSlopeField α (scaleTransverseTensor G R) c ψ) (Ioi M) := by
  have hlocal := transverseScale_locally_uniform_highEnergy_of_fixedTransverse α hα G c ψ (by
    intro R hR
    let β : Cell → ℝ := fun x => R⁻¹*α x
    have hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
      simp only [β,Complex.ofReal_mul]
      exact contDiff_const.mul hα
    obtain ⟨ε,hε,M,hTail⟩ := hHigh β hβ (fun x => mul_pos (inv_pos.mpr hR) (hαpos x))
    exact ⟨ε,hε,M,fun r hr hb E he => hTail r hr hb E (mem_Ici.mpr (mem_Ioi.mp he).le)⟩)
  apply exists_uniform_highEnergy_cutoff_of_isCompact _ K hK
  intro R hR
  obtain ⟨M,hM⟩ := hlocal R (hKpos hR)
  exact ⟨M, by filter_upwards [hM] with t ht htK using ht (hKpos htK)⟩

end PeriodicAcoustic.Class40





