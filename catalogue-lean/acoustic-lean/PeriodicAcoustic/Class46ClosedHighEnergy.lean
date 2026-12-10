import PeriodicAcoustic.Class42RationalClosedChart
import PeriodicAcoustic.Class42ResolventWindowTransfer

/-! The marked Class 42 high-energy threshold works for arbitrary
families. Norm-resolvent convergence supplies the remaining window. -/

noncomputable section

open Filter Function Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class46

open Class37 Class39 Class40 Class42 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A single threshold works for every member of a family with a common
axial floor and four axial derivative bounds in fixed marked geometry. -/
theorem eventually_uniform_highEnergy_omission_of_closed_chart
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
    (c : TransversePhase)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i)) :
    ∀ᶠ E : ℝ in atTop, ∀ i,
      ∃ k : Phase, ¬ Present (closedSlopeField (α i) G c ψ) k E := by
  rcases rationalSlope_or_exists_irrational c with ⟨q,hq,w,rfl⟩ | hc
  · exact eventually_uniform_highEnergy_omission_of_rational_closed_chart
      η ζ hη hζ hl hr G C hCsym hG hc₀ hC q hq w hp hψ α hα ha haB hFloor hBudget
  · have h := eventually_uniform_highEnergy_omission_of_irrational_closed_chart
      η ζ hη hζ hl hr G C hCsym hG hc₀ hC c hc hp hψ ha (ha.le.trans haB)
    exact h.mono fun _ hE i => hE (α i) (hα i) (hFloor i) (hBudget i)

/-- The same finite omission panel transfers the bounded energy window
under norm-resolvent convergence at each fixed real phase. -/
theorem eventually_noFlatOn_of_uniformHighEnergy_of_fibreResolvent_tendsto
    {ι : Type*} (l : Filter ι)
    (A₀ : Field) (hA₀ : BoundedField A₀)
    (A : ι → Field) (hA : ∀ i, BoundedField (A i))
    {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hell₀ : RealElliptic A₀ a₀) (hell : ∀ i, RealElliptic (A i) a)
    (hbase : NoFlatOn A₀ univ)
    (hHigh : ∃ T : ℝ, ∀ᶠ i in l, NoFlatOn (A i) (Ici T))
    (hconv : ∀ k, Tendsto (fun i => fibreResolvent (A i) (hA i) a ha (hell i) k)
      l (𝓝 (fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k))) :
    ∀ᶠ i in l, NoFlatOn (A i) univ := by
  obtain ⟨T,hT⟩ := hHigh
  obtain ⟨_,hWindow⟩ := exists_finite_omitting_panel_of_fibreResolvent_tendsto l A₀ hA₀ A hA
    ha₀ ha hell₀ hell (Icc 0 T) isCompact_Icc (fun _ h => h.1) (fun E _ => hbase E (mem_univ E)) hconv
  filter_upwards [hT,hWindow] with i hTail hBounded
  apply noFlatOn_univ_of_window_and_tail (A i) (hA i) ha.le (hell i) (M := T)
  · intro E hE
    obtain ⟨k,_,hk⟩ := hBounded E hE
    exact ⟨k,hk⟩
  · exact fun E hE => hTail E (mem_Ioi.mp hE).le

end PeriodicAcoustic.Class46
