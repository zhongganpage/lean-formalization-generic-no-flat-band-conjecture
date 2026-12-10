import PeriodicAcoustic.Class42ZeroSlopeUniformHighEnergy
import PeriodicAcoustic.Class42WoundAllEnergyTransfer
import PeriodicAcoustic.Class40ClosedSlopeChartPotential

/-! Zero-slope high-energy omission and the original wound family under
a fixed marked chart. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class37 Class39 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The varying-profile zero-slope threshold transfers through a fixed
marked transverse chart, including its stationary scalar potential. -/
theorem eventually_uniform_highEnergy_omission_of_zero_closed_chart
    {ι : Type*} (η ζ : Fin 2 → TransverseCell → ℝ)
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
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i)) :
    ∀ᶠ E : ℝ in atTop, ∀ i,
      ∃ k : Phase, ¬ Present (closedSlopeField (α i) G 0 ψ) k E := by
  obtain ⟨V,hV,_hVc,hVt,_,hEquiv⟩ := exists_closedSlopeTransverseChart_present_iff_fixedPotential
    η ζ hη hζ hl hr G C hCsym hG 0 hp hψ
  let q (i : ι) := closedChartTransportedProfile ζ ψ 0 (α i)
  have hq (i : ι) := closedChartTransportedProfile_smooth ζ hζ hψ 0 (hα i)
  have hHigh := eventually_uniform_highEnergy_omission_of_zero_slope C hCsym hc₀ hC
    q hq ha haB (fun i _ => hFloor i _)
    (fun i => axialDerivativesBounded_closedChartTransportedProfile (hBudget i) ζ hp 0) V hV hVt
  filter_upwards [hHigh] with E hE
  intro i
  obtain ⟨k,hk⟩ := hE i
  exact ⟨k,fun h => hk ((hEquiv (α i) (Complex.continuous_re.comp (hα i).continuous) k E).mp h)⟩

/-- At zero marked closed slope the double winding has all-energy
omission when the original reference has no flat bands. -/
theorem eventually_noFlatOn_zero_closed_chart_winding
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
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ (N : ℕ) x, a ≤ α x + β (transverseFastPoint x (N • transversePoint x))) :
    let A₀ := closedSlopeField α G 0 ψ
    ∀ (_hA₀ : ∀ i j, Continuous fun x => A₀ x i j)
      (_hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
      (_hAx₀ : SmoothPeriodicScalar (fun x => (A₀ x 0 0 : ℂ)))
      (_hStatic : ∀ t : ℝ, ∀ x : Cell, ∀ i j, ¬ (i = 0 ∧ j = 0) →
        A₀ (x + coordinateShift 0 t) i j = A₀ x i j)
      {b : ℝ} (_hb : 0 < b) (_hEll₀ : RealElliptic A₀ b)
      (_hEll : ∀ N, RealElliptic (woundAxialField A₀ β N) b)
      (_hBase : NoFlatOn A₀ univ),
      ∀ᶠ N : ℕ in atTop, NoFlatOn (woundAxialField A₀ β N) univ := by
  dsimp only
  intro hA₀ hs₀ hAx₀ hStatic b hb hEll₀ hEll hBase
  let A₀ := closedSlopeField α G 0 ψ
  let d (N : ℕ) (x : Cell) := β (transverseFastPoint x (N • transversePoint x))
  let P (N : ℕ) := α+d N
  have hds (N : ℕ) : SmoothPeriodicScalar (fun x => (d N x : ℂ)) := transverseFastWinding_smooth hβ N
  have hPs (N : ℕ) : SmoothPeriodicScalar (fun x => (P N x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (P N (torusProjection x) : ℂ))
    simpa only [P,Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using hα.add (hds N)
  obtain ⟨B₀,_hB₀,hBBase⟩ := exists_axialDerivativesBounded_of_smooth hα 4
  obtain ⟨B₁,_hB₁,_,hBWind⟩ := exists_transverseFastAxialDerivativesBounded hβ 4
  have hBudget (N : ℕ) : AxialDerivativesBounded 4 (B₀+B₁) (P N) :=
    hBBase.add (hBWind N) hα (hds N)
  have haB : a ≤ B₀+B₁ := (hFloor 0 0).trans ((le_abs_self (P 0 0)).trans (hBudget 0 0 (by decide) 0))
  have hWound (N : ℕ) : woundAxialField A₀ β N = closedSlopeField (P N) G 0 ψ := by
    funext x i j
    simp only [woundAxialField,A₀,P,closedSlopeField,stationaryField,Pi.add_apply,d]
    split_ifs <;> ring
  have hHigh := eventually_uniform_highEnergy_omission_of_zero_closed_chart
    η ζ hη hζ hl hr G C hCsym hG hc₀ hC hp hψ P hPs ha haB hFloor hBudget
  obtain ⟨T,hT⟩ := eventually_atTop.mp hHigh
  refine eventually_noFlatOn_wound_of_uniformHighEnergy A₀ hA₀ hs₀ hAx₀ hStatic
    β hβ hMean hb hEll₀ hEll hBase ⟨T,Eventually.of_forall (fun N E hE => ?_)⟩
  rw [hWound N]
  exact hT E hE N

end PeriodicAcoustic.Class42
