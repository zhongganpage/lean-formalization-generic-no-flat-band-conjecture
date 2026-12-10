import PeriodicAcoustic.Class42IrrationalUniformHighEnergy
import PeriodicAcoustic.Class42WindingIndexTranslation
import PeriodicAcoustic.Class40ClosedSlopeChartPotential
import PeriodicAcoustic.Class40WindowStability

/-! The common irrational high-energy cutoff is invariant under a fixed
marked transverse chart and its periodic shear. The compact-window step
remains in the original physical coordinates. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class37 Class39 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1400000 in
/-- A fixed marked chart and its scalar potential preserve uniform high-energy
omission over profiles with a common floor and axial derivative bounds. -/
theorem eventually_uniform_highEnergy_omission_of_irrational_closed_chart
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
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∀ᶠ E : ℝ in atTop, ∀ α : Cell → ℝ, SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      (∀ x, a ≤ α x) → AxialDerivativesBounded 4 B α →
      ∃ k : Phase, ¬ Present (closedSlopeField α G c ψ) k E := by
  obtain ⟨V,hV,hVc,hVt,_,hEquiv⟩ := exists_closedSlopeTransverseChart_present_iff_fixedPotential
    η ζ hη hζ hl hr G C hCsym hG c hp hψ
  let Vy : TransverseCell → ℝ := fun y => V (axialCirclePoint 0 y)
  have hVy : Continuous Vy := hVc.comp (continuous_axialCirclePoint_right 0)
  have he : Vy ∘ transversePoint = V := by
    funext x
    apply hVt
    intro i hi
    exact Fin.cases (fun h => (h rfl).elim) (fun _ _ => rfl) i hi
  have hcongr {U W : Cell → ℝ} (hU : BoundedPotential U) (hW : BoundedPotential W) (h : U = W) :
      potentialOperator U hU = potentialOperator W hW := by
    subst W
    rfl
  have hOp : fullTransversePotential Vy hVy = potentialOperator V hV := hcongr _ hV he
  obtain ⟨τ,hτ,hHigh⟩ := exists_uniform_highEnergy_omission_of_irrational_slope
    C hCsym hc₀ hC c hc ha hB Vy hVy
  filter_upwards [hHigh] with E hE
  intro α hα hFloor hBudget
  let q := closedChartTransportedProfile ζ ψ c α
  have hq := closedChartTransportedProfile_smooth ζ hζ hψ c hα
  obtain ⟨k,hk⟩ := (hE q hq (fun _ => hFloor _)
    (axialDerivativesBounded_closedChartTransportedProfile hBudget ζ hp c)).2
  rw [hOp] at hk
  exact ⟨k,fun h => hk ((hEquiv α (Complex.continuous_re.comp hα.continuous) k E).mp h)⟩

set_option maxHeartbeats 1700000 in
/-- At an irrational marked closed slope the wound family is all-energy
omitting once the original physical compact-window assumptions hold. -/
theorem eventually_noFlatOn_irrational_closed_chart_winding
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
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ (N : ℕ) x, a ≤ α x + β (transverseFastPoint x (N • transversePoint x))) :
    let A₀ := closedSlopeField α G c ψ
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
  let A₀ := closedSlopeField α G c ψ
  let d (N : ℕ) (x : Cell) := β (transverseFastPoint x (N • transversePoint x))
  let P (N : ℕ) := α+d N
  have hds (N : ℕ) : SmoothPeriodicScalar (fun x => (d N x : ℂ)) := transverseFastWinding_smooth hβ N
  have hPs (N : ℕ) : SmoothPeriodicScalar (fun x => (P N x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (P N (torusProjection x) : ℂ))
    simpa only [P,Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using hα.add (hds N)
  obtain ⟨B₀,hB₀,hBBase⟩ := exists_axialDerivativesBounded_of_smooth hα 4
  obtain ⟨B₁,hB₁,_,hBWind⟩ := exists_transverseFastAxialDerivativesBounded hβ 4
  have hBudget (N : ℕ) : AxialDerivativesBounded 4 (B₀+B₁) (P N) :=
    hBBase.add (hBWind N) hα (hds N)
  have hWound (N : ℕ) : woundAxialField A₀ β N = closedSlopeField (P N) G c ψ := by
    funext x i j
    simp only [woundAxialField,A₀,P,closedSlopeField,stationaryField,Pi.add_apply,d]
    split_ifs <;> ring
  have hA (N : ℕ) : BoundedField (woundAxialField A₀ β N) := by
    apply continuous_boundedField
    intro i j
    by_cases hij : i = 0 ∧ j = 0
    · simp only [woundAxialField,ite_eq_left hij]
      exact (hA₀ i j).add (Complex.continuous_re.comp (hds N).continuous)
    · simpa only [woundAxialField,ite_eq_right hij,add_zero] using hA₀ i j
  have hHigh := eventually_uniform_highEnergy_omission_of_irrational_closed_chart
    η ζ hη hζ hl hr G C hCsym hG hc₀ hC c hc hp hψ ha (add_nonneg hB₀ hB₁)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hHigh
  obtain ⟨F,hCompact⟩ := exists_wound_original_coordinate_finite_omitting_panel
    A₀ hA₀ hs₀ hAx₀ hStatic β hβ hMean hb hEll₀ hEll
    (Icc 0 T) isCompact_Icc (fun _ hx => hx.1) (fun E _ => hBase E (mem_univ E))
  filter_upwards [hCompact] with N hN
  apply noFlatOn_univ_of_window_and_tail _ (hA N) hb.le (hEll N) (M := T)
  · intro E hE
    obtain ⟨k,_,hk⟩ := hN E hE
    exact ⟨k,hk⟩
  · intro E hE
    rw [hWound N]
    exact hT E (mem_Ioi.mp hE).le (P N) (hPs N) (hFloor N) (hBudget N)

set_option maxHeartbeats 1700000 in
/-- An eventual conductivity floor is sufficient. Translating the fast
arguments preserves their mean and shifts the entire winding sequence. -/
theorem eventually_noFlatOn_irrational_closed_chart_winding_of_eventual_floor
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
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x, a ≤ α x + β (transverseFastPoint x (N • transversePoint x))) :
    let A₀ := closedSlopeField α G c ψ
    ∀ (_hA₀ : ∀ i j, Continuous fun x => A₀ x i j)
      (_hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
      (_hAx₀ : SmoothPeriodicScalar (fun x => (A₀ x 0 0 : ℂ)))
      (_hStatic : ∀ t : ℝ, ∀ x : Cell, ∀ i j, ¬ (i = 0 ∧ j = 0) →
        A₀ (x + coordinateShift 0 t) i j = A₀ x i j)
      {b : ℝ} (_hb : 0 < b) (_hEll₀ : RealElliptic A₀ b)
      (_hEll : ∀ᶠ N : ℕ in atTop, RealElliptic (woundAxialField A₀ β N) b)
      (_hBase : NoFlatOn A₀ univ),
      ∀ᶠ N : ℕ in atTop, NoFlatOn (woundAxialField A₀ β N) univ := by
  dsimp only
  intro hA₀ hs₀ hAx₀ hStatic b hb hEll₀ hEll hBase
  let A₀ := closedSlopeField α G c ψ
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hFloor.and hEll)
  let β' := translatedFastProfile M β
  have hPhys (N : ℕ) : woundAxialField A₀ β' N = woundAxialField A₀ β (N+M) :=
    translatedFastProfile_woundField M N A₀ β
  have hF (N : ℕ) (x : Cell) : a ≤ α x + β' (transverseFastPoint x (N • transversePoint x)) := by
    rw [show β' = translatedFastProfile M β from rfl,translatedFastProfile_winding]
    exact (hM (N+M) (by omega)).1 x
  have hE (N : ℕ) : RealElliptic (woundAxialField A₀ β' N) b := by
    rw [hPhys]
    exact (hM (N+M) (by omega)).2
  have h := eventually_noFlatOn_irrational_closed_chart_winding η ζ hη hζ hl hr G C hCsym hG
    hc₀ hC c hc hp hψ α hα β' (translatedFastProfile_smooth M hβ) (translatedFastProfile_mean M hMean)
    ha hF hA₀ hs₀ hAx₀ hStatic hb hEll₀ hE hBase
  exact eventually_noFlatOn_wound_of_translatedFastProfile M A₀ β h

end PeriodicAcoustic.Class42
