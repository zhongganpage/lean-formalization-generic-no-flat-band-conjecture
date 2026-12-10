import PeriodicAcoustic.Class40ClosedSlopeChartPotential
import PeriodicAcoustic.Class40ScaleNormalization
import PeriodicAcoustic.Class37TransverseCoordinateThinBand

/-! The consequences of uniform high-energy stability depend only on
the closed-slope geometry and the verified transverse thin-band condition. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The small-error high-energy control of Class 40, as a property of
a fixed closed slope and fixed transverse conductivity. -/
def ClosedSlopeHighEnergyStability (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : TransversePhase) (ψ : Cell → ℝ) : Prop :=
  ∀ α : Cell → ℝ, SmoothPeriodicScalar (fun x => (α x : ℂ)) → (∀ x, 0 < α x) →
    ∃ ε > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
      NoFlatOn (closedSlopeField (α+r) G c ψ) (Ici M)

/-- A corresponding stationary property accounts for the bounded
transverse potential induced by the product chart. -/
def StationarySlopeHighEnergyStability (C : Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase) : Prop :=
  ∀ (V : Cell → ℝ) (hV : BoundedPotential V), Continuous V → TransverseFunction V →
    ∀ α : Cell → ℝ, SmoothPeriodicScalar (fun x => (α x : ℂ)) → (∀ x, 0 < α x) →
      ∃ ε > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
        SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
          ∀ E ∈ Ici M, ∃ k : Phase,
            ¬ PresentWithPotential (stationaryField (α+r) (fun _ => C) c) (potentialOperator V hV) k E

/-- The marked product chart preserves a stationary high-energy radius
when it is measured only in the first four axial derivatives and value. -/
theorem closedSlopeHighEnergyStability_of_transverse_product_chart
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r *
      transverseDisplacementMatrix η y j r) = C i j)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hTail : StationarySlopeHighEnergyStability C c) :
    ClosedSlopeHighEnergyStability G c ψ := by
  obtain ⟨V,hV,hVc,hVt,_,hEquiv⟩ := exists_closedSlopeTransverseChart_present_iff_fixedPotential
    η ζ hη hζ hl hr G C hCsym hG c hp hψ
  intro α hα hPos
  let a := closedChartTransportedProfile ζ ψ c α
  have ha := closedChartTransportedProfile_smooth ζ hζ hψ c hα
  obtain ⟨ε,hε,M,hStable⟩ := hTail V hV hVc hVt a ha (fun x => hPos _)
  refine ⟨ε,hε,M,fun r hr hSmall E hE => ?_⟩
  let w := closedChartTransportedProfile ζ ψ c r
  have hw := closedChartTransportedProfile_smooth ζ hζ hψ c hr
  obtain ⟨k,hk⟩ := hStable w hw (axialDerivativesBounded_closedChartTransportedProfile hSmall ζ hp c) E hE
  refine ⟨k,fun he => hk ?_⟩
  have hc : Continuous (α+r) :=
    (Complex.continuous_re.comp hα.continuous).add (Complex.continuous_re.comp hr.continuous)
  have hPresent := (hEquiv (α+r) hc k E).mp he
  rwa [closedChartTransportedProfile_add] at hPresent

private theorem ClosedSlopeHighEnergyStability.openTail
    {G : TransverseCell → Fin 2 → Fin 2 → ℝ} {c : TransversePhase} {ψ : Cell → ℝ}
    (hHigh : ClosedSlopeHighEnergyStability G c ψ)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x) :
    ∃ ε > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
      NoFlatOn (closedSlopeField (α+r) G c ψ) (Ioi M) := by
  obtain ⟨ε,hε,M,hTail⟩ := hHigh α hα hαpos
  exact ⟨ε,hε,M,fun r hr hb E he => hTail r hr hb E (mem_Ici.mpr (mem_Ioi.mp he).le)⟩

set_option maxHeartbeats 1500000 in
/-- High-energy stability for a fixed closed slope gives all-energy
stability at each all-energy anchor and finiteness on the two parameter
paths. The scale assertion holds on the entire half-line above any
positive lower bound, using the established large-scale comparison. -/
theorem closedSlope_stability_and_finiteExceptions_of_highEnergy
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (hThin : UniformTransverseThinBand G)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hHigh : ClosedSlopeHighEnergyStability G c ψ)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x) :
    (NoFlatOn (closedSlopeField α G c ψ) univ →
      ∃ ε > 0, ∀ p : Cell → ℝ, SmoothPeriodicScalar (fun x => (p x : ℂ)) →
        AxialDerivativesBounded 4 ε p → NoFlatOn (closedSlopeField (α+p) G c ψ) univ) ∧
    (∀ l : ℝ, 0 < l →
      {R ∈ Ici l | ∃ E, Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E}.Finite) ∧
    (∀ a : ℝ, 0 < a → (∀ x, a < α x) →
      {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (closedSlopeField (fun x => a+t*(α x-a)) G c ψ) E}.Finite) := by
  refine ⟨fun hAnchor => ?_,?_,?_⟩
  · exact closedSlopeField_allEnergy_of_uniform_highEnergy α
      (Complex.continuous_re.comp hα.continuous) hαpos G hGc hGpos c hp hψ hAnchor
      (hHigh.openTail α hα hαpos)
  · have hlocal := transverseScale_locally_uniform_highEnergy_of_fixedTransverse α hα G c ψ (by
      intro R hR
      let β : Cell → ℝ := fun x => R⁻¹*α x
      have hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
        simp only [β,Complex.ofReal_mul]
        exact contDiff_const.mul hα
      exact hHigh.openTail β hβ (fun x => mul_pos (inv_pos.mpr hR) (hαpos x)))
    have hFinite := transverseScale_flatParameters_finite_of_locally_uniform_highEnergy α hα hαpos
      G hGc hGsym hGpos hThin c hp hψ hlocal
    obtain ⟨R₀,_,hAbove⟩ := closedSlopeField_allEnergy_noFlat_of_smooth_of_thinBand
      α hα hαpos G hGc hGsym hGpos hThin
    intro l hl
    apply (hFinite l (max l R₀) hl (le_max_left _ _)).subset
    rintro R ⟨hR,E,hE⟩
    have hR₀ : R ≤ R₀ := le_of_not_gt (fun h => hAbove R h c ψ hp hψ E hE)
    exact ⟨⟨hR,hR₀.trans (le_max_right _ _)⟩,E,hE⟩
  · intro a ha hfloor
    obtain ⟨g,hg,hAvoid⟩ := exists_uniform_transverseWeak_phase_avoidance (ι := Unit) G hGc hGsym hGpos hThin
    have homit (E : ℝ) : ∃ b, ¬ TransversePresent G b E := by
      obtain ⟨b,_,h⟩ := hAvoid (fun _ => 0) (fun _ => E)
      have hh := h () E (mem_Icc.mpr ⟨sub_le_self _ hg.le,le_add_of_nonneg_right hg.le⟩)
      refine ⟨b,fun he => hh ?_⟩
      simpa only [add_zero] using (transversePresent_iff_transverseWeakPresent G hGc b E).mp he
    apply axialInterpolation_flatParameters_finite_of_locally_uniform_highEnergy
      α hα ha hfloor G hGc hGsym hGpos c hp hψ homit
    intro t ht
    let β : Cell → ℝ := fun x => a+t*(α x-a)
    have hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
      simp only [β,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
      exact contDiff_const.add (contDiff_const.mul (hα.sub contDiff_const))
    exact hHigh.openTail β hβ
      (fun x => add_pos_of_pos_of_nonneg ha (mul_nonneg ht.1 (sub_nonneg.mpr (hfloor x).le)))

end PeriodicAcoustic.Class40

