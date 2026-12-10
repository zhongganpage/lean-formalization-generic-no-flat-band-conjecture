import PeriodicAcoustic.Class46ClosedGeometry
import PeriodicAcoustic.Class46WeakStarFloor
import PeriodicAcoustic.Class46WeakStarResolvent

/-! The weak transverse limit preserves the bounded physical omission
window. The marked Class 42 threshold supplies the remaining energies. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class46

open Class35 Class37 Class39 Class40 Class42 Class43

attribute [local instance] circleHaarMeasureSpace

theorem closedSlopeField_bounded
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : TransversePhase) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    BoundedField (closedSlopeField α G c ψ) :=
  continuous_boundedField (closedSlopeField_continuous α hα G hG c ψ hψ)

set_option maxHeartbeats 2000000 in
/-- Weak-star convergence of the axial profile in the original coordinates
gives norm-resolvent convergence uniformly at all real phases. -/
theorem exists_closedSlopeField_fibreResolvent_uniform_convergence_of_weakStar
    {ι : Type*} (l : Filter ι) [l.NeBot]
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α₀ : Cell → ℝ) (hα₀ : SmoothPeriodicScalar (fun x => (α₀ x : ℂ)))
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 1 B (α i))
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x : Cell, ((α i x-α₀ x : ℝ) : ℂ)*φ x) l (𝓝 0)) :
    let A₀ := closedSlopeField α₀ G c ψ
    let A (i : ι) := closedSlopeField (α i) G c ψ
    let hA₀ := closedSlopeField_bounded α₀ (Complex.continuous_re.comp hα₀.continuous) G hGc c ψ hψ
    let hA (i : ι) := closedSlopeField_bounded (α i) (Complex.continuous_re.comp (hα i).continuous) G hGc c ψ hψ
    ∃ (b : ℝ) (hb : 0 < b) (hell₀ : RealElliptic A₀ b) (hell : ∀ i, RealElliptic (A i) b),
      ∀ ε > 0, ∀ᶠ i in l, ∀ k : Phase,
        ‖fibreResolvent A₀ hA₀ b hb hell₀ k - fibreResolvent (A i) (hA i) b hb (hell i) k‖ ≤ ε := by
  dsimp only
  let A₀ := closedSlopeField α₀ G c ψ
  let A (i : ι) := closedSlopeField (α i) G c ψ
  have hα₀c : Continuous α₀ := Complex.continuous_re.comp hα₀.continuous
  have hαc (i : ι) : Continuous (α i) := Complex.continuous_re.comp (hα i).continuous
  let hA₀ := closedSlopeField_bounded α₀ hα₀c G hGc c ψ hψ
  let hA (i : ι) := closedSlopeField_bounded (α i) (hαc i) G hGc c ψ hψ
  have hs₀ (x : Cell) (i j : Fin 3) : A₀ x i j = A₀ x j i :=
    stationaryField_symmetric α₀ G (fun k => c k+realCoordinateDeriv k.succ ψ x) hGsym x i j
  have hFloor₀ := axialFloor_of_weakStar l α₀ hα₀c α hαc hFloor hWeak
  obtain ⟨b,hb,hEll⟩ := exists_closedSlopeField_commonEllipticity G hGc hGpos c ψ hψ ha
  let hell₀ := hEll α₀ hFloor₀
  let hell (i : ι) := hEll (α i) (hFloor i)
  obtain ⟨B₀,hB₀,hBud₀⟩ := exists_axialDerivativesBounded_of_smooth hα₀ 1
  let L := B+B₀
  have hB : 0 ≤ B := ha.le.trans haB
  have hL : 0 ≤ L := add_nonneg hB hB₀
  have hLip₀ : AxialEntryLipschitz A₀ L := closedSlopeField_axialEntryLipschitz_of_budget α₀ hα₀ G c hp
    (fun n hn x => (hBud₀ n hn x).trans (le_add_of_nonneg_left hB))
  have hLip (i : ι) : AxialEntryLipschitz (A i) L := closedSlopeField_axialEntryLipschitz_of_budget
    (α i) (hα i) G c hp (fun n hn x => (hBudget i n hn x).trans (le_add_of_nonneg_right hB₀))
  let d (i : ι) (x : Cell) := α i x-α₀ x
  have hd (i : ι) : BoundedPotential (d i) := continuous_boundedPotential ((hαc i).sub hα₀c)
  have hBound (i : ι) : ∀ᵐ x ∂(volume : Measure Cell), |d i x| ≤ L := by
    filter_upwards [] with x
    exact (abs_sub _ _).trans (add_le_add (hBudget i 0 (by decide) x) (hBud₀ 0 (by decide) x))
  refine ⟨b,hb,hell₀,hell,fun ε hε => ?_⟩
  exact eventually_fibreResolvent_opNorm_le_of_axialEntryLipschitz_of_weakStar
    l A₀ hA₀ hs₀ A hA hb hL hell₀ hell hLip₀ hLip d hd
    (fun i => closedSlopeField_axialReplacement (α i) α₀ G c ψ) hL hBound hWeak hε

set_option maxHeartbeats 2200000 in
/-- In the fixed marked closed-slope geometry, a smooth no-flat reference
remains an all-energy omission reference under weak-star axial convergence. -/
theorem eventually_noFlatOn_closed_chart_of_weakStar
    {ι : Type*} (l : Filter ι) [l.NeBot]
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
    (c : TransversePhase)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α₀ : Cell → ℝ) (hα₀ : SmoothPeriodicScalar (fun x => (α₀ x : ℂ)))
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x : Cell, ((α i x-α₀ x : ℝ) : ℂ)*φ x) l (𝓝 0))
    (hBase : NoFlatOn (closedSlopeField α₀ G c ψ) univ) :
    ∀ᶠ i in l, NoFlatOn (closedSlopeField (α i) G c ψ) univ := by
  have hHigh := eventually_uniform_highEnergy_omission_of_closed_chart
    η ζ hη hζ hl hr G C hCsym hG hc₀ hC c hp hψ α hα ha haB hFloor hBudget
  obtain ⟨T,hT⟩ := eventually_atTop.mp hHigh
  have hBud (i : ι) : AxialDerivativesBounded 1 B (α i) := fun n hn x =>
    hBudget i n (hn.trans (by decide)) x
  obtain ⟨b,hb,hell₀,hell,hConv⟩ := exists_closedSlopeField_fibreResolvent_uniform_convergence_of_weakStar l
    G hGc hGsym hGpos c hp hψ α₀ hα₀ α hα ha haB hFloor hBud hWeak
  apply eventually_noFlatOn_of_uniformHighEnergy_of_fibreResolvent_tendsto l _ _ _ _
    hb hb hell₀ hell hBase ⟨T,Eventually.of_forall (fun i E hE => hT E hE i)⟩
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hConv (ε/2) (half_pos hε)] with i hi
  rw [dist_comm,dist_eq_norm]
  exact (hi k).trans_lt (half_lt_self hε)

end PeriodicAcoustic.Class46
