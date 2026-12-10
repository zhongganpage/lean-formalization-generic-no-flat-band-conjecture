import PeriodicAcoustic.Class40ZeroSlopeHighEnergy
import PeriodicAcoustic.Class39VariableTransverseNoFlat

/-! Transverse coordinate transport of the uniform zero-slope
high-energy estimate. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A fixed transverse product chart preserves the original axial error
radius and gives a uniform high-energy cutoff for the variable tensor. -/
theorem exists_highEnergy_smallError_noFlatOn_of_transverse_product_chart
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded 4 B α) :
    ∃ ε > 0, ∃ M : ℝ, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField (α+p) G 0) (Ici M) := by
  let A := transverseTransportedAxialProfile ζ α
  have hA : SmoothPeriodicScalar (fun x => (A x : ℂ)) := transverseTransportedAxialProfile_smooth ζ hζ hα
  obtain ⟨V,hV,hVtrans,_,hEquiv⟩ :=
    exists_transverseProductDisplacement_present_iff_fixedPotential η ζ hη hζ hl hr G C hCsym hG
  obtain ⟨ε,hε,hTail⟩ := exists_highEnergy_smallError_of_constant_transverse C hCsym hc₀ hC
    A hA ha hB (fun x => hFloor (displacementMap (transverseProductDisplacement ζ) x))
    (hBudget.transverseTransportedAxialProfile ζ) V hV hVtrans
  obtain ⟨M,hM⟩ := eventually_atTop.mp hTail
  refine ⟨ε,hε,M,fun p hp hb E hE => ?_⟩
  let P := transverseTransportedAxialProfile ζ p
  obtain ⟨k,hk⟩ := hM E hE P (transverseTransportedAxialProfile_smooth ζ hζ hp)
    (hb.transverseTransportedAxialProfile ζ)
  have hc : Continuous (α+p) :=
    (Complex.continuous_re.comp hα.continuous).add (Complex.continuous_re.comp hp.continuous)
  exact ⟨k,fun h => hk ((hEquiv (α+p) hc k E).mp h)⟩

end PeriodicAcoustic.Class40
