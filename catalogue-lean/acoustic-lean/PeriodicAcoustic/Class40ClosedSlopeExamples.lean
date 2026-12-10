import PeriodicAcoustic.Class40ClosedSlopeNoFlat
import PeriodicAcoustic.Class37IndependentOpticalCharts
import PeriodicAcoustic.Class40BenchmarkNoFlat

/-! The constant and independent positive diagonal transverse blocks in
the source are literal instances. -/

noncomputable section

open Function Set UnitAddTorus
open scoped BigOperators ContDiff Topology Matrix

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- A fixed constant positive definite transverse matrix requires the
identity chart. -/
theorem constantTransverseClosedSlope_stability_and_finiteExceptions
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x) :
    let G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ := fun _ => C
    (NoFlatOn (closedSlopeField α G c ψ) univ →
      ∃ ε > 0, ∀ p : Cell → ℝ, SmoothPeriodicScalar (fun x => (p x : ℂ)) →
        AxialDerivativesBounded 4 ε p → NoFlatOn (closedSlopeField (α+p) G c ψ) univ) ∧
    (∀ l : ℝ, 0 < l →
      {R ∈ Ici l | ∃ E, Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E}.Finite) ∧
    (∀ a₀ : ℝ, 0 < a₀ → (∀ x, a₀ < α x) →
      {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (closedSlopeField (fun x => a₀+t*(α x-a₀)) G c ψ) E}.Finite) := by
  let η : Fin 2 → TransverseCell → ℝ := fun _ _ => 0
  have hη (j : Fin 2) : ContDiff ℝ ∞ (η j ∘ transverseTorusProjection) := contDiff_const
  have hID : LeftInverse (transverseDisplacementLift η) (transverseDisplacementLift η) := by
    intro y
    funext i
    simp [transverseDisplacementLift,η]
  have hD (y : TransverseCell) (i j : Fin 2) :
      transverseDisplacementMatrix η y i j = if i = j then 1 else 0 := by
    simp [transverseDisplacementMatrix,η]
  have hPush (y : TransverseCell) (i j : Fin 2) :
      (∑ p, ∑ r, transverseDisplacementMatrix η y i p*C p r*transverseDisplacementMatrix η y j r) = C i j := by
    simp only [hD,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  exact closedSlope_stability_and_finiteExceptions_of_admissible_transverse_chart η η hη hη hID hID
    (fun _ => C) (fun _ _ => continuous_const) (fun _ => hCsym) (constantTransverse_pointwisePositive C hc₀ hC)
    C hCsym hPush hc₀ hC c hp hs α hα hαpos

/-- Independent smooth positive diagonal entries admit unrestricted
contrast in the original period-one coordinates. -/
theorem independentTransverseClosedSlope_stability_and_finiteExceptions
    (a : Fin 2 → UnitAddCircle → ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => a j (t : UnitAddCircle)))
    (hpos : ∀ j t, 0 < a j t)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x) :
    let G := independentTransverseConductivity a
    (NoFlatOn (closedSlopeField α G c ψ) univ →
      ∃ ε > 0, ∀ p : Cell → ℝ, SmoothPeriodicScalar (fun x => (p x : ℂ)) →
        AxialDerivativesBounded 4 ε p → NoFlatOn (closedSlopeField (α+p) G c ψ) univ) ∧
    (∀ l : ℝ, 0 < l →
      {R ∈ Ici l | ∃ E, Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E}.Finite) ∧
    (∀ a₀ : ℝ, 0 < a₀ → (∀ x, a₀ < α x) →
      {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (closedSlopeField (fun x => a₀+t*(α x-a₀)) G c ψ) E}.Finite) := by
  let G := independentTransverseConductivity a
  obtain ⟨η,ζ,C,γ,hη,hζ,hl,hr,hGc,hGsym,_,hCsym,hγ,hC,hG⟩ :=
    exists_independent_transverseOpticalCharts a ha hpos
  have hGpos (y : TransverseCell) (v : TransversePhase) (hv : v ≠ 0) :
      0 < ∑ i, ∑ j, G y i j*(v i*v j) := by
    have hv' : 0 < v 0^2+v 1^2 := by
      by_contra! hn
      have h₀ : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
      have h₁ : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
      apply hv
      funext i
      fin_cases i <;> assumption
    let m := min (a 0 (y 0)) (a 1 (y 1))
    have hm : 0 < m := lt_min (hpos 0 _) (hpos 1 _)
    simp only [G,independentTransverseConductivity,Matrix.diagonal_apply,Fin.sum_univ_two,ite_true,
      show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,ite_false,zero_mul,add_zero,zero_add,← pow_two]
    exact (mul_pos hm hv').trans_le (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
  exact closedSlope_stability_and_finiteExceptions_of_admissible_transverse_chart η ζ hη hζ hl hr G
    hGc hGsym hGpos C hCsym hG hγ hC c hp hs α hα hαpos

/-- The new first axial harmonic breaks the reference's half-period.
The two profile values test this on the original torus. -/
theorem benchmarkProfile_breaks_halfAxialPeriod {ε : ℝ} (hε : ε ≠ 0) :
    benchmarkProfile ε (torusProjection ![1/2,0,0]) ≠ benchmarkProfile ε (torusProjection 0) := by
  rw [benchmarkProfile_lift,benchmarkProfile_lift]
  have hv (x y z : ℝ) : (![x,y,z] : Phase) 2 = z := rfl
  norm_num [hv]
  rw [show 2*Real.pi*(1/2) = Real.pi by ring,Real.cos_pi]
  intro h
  apply hε
  linarith only [h]


/-- Every positive smooth single harmonic of every positive axial order
is an all-energy reference for small four-derivative perturbations. -/
theorem closedSlopeAxialHarmonic_allEnergy_small_error_of_admissible_transverse_chart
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
    (m : ℕ) (hm : 0 < m) (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hContrast : ∀ y, 2*‖β y‖ < a y)
    (hα : SmoothPeriodicScalar (fun x => (Class35.axialHarmonicProfile (m : ℤ) a β x : ℂ))) :
    let α := Class35.axialHarmonicProfile (m : ℤ) a β
    ∃ ε > 0, ∀ p : Cell → ℝ, SmoothPeriodicScalar (fun x => (p x : ℂ)) →
      AxialDerivativesBounded 4 ε p → NoFlatOn (closedSlopeField (α+p) G c ψ) univ := by
  let α := Class35.axialHarmonicProfile (m : ℤ) a β
  have hPos (x : Cell) : 0 < α x := by
    have hn : ‖fourier (m : ℤ) (x 0)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
    have hRe := (abs_le.mp (Complex.abs_re_le_norm (β (transversePoint x)*fourier (m : ℤ) (x 0)))).1
    rw [norm_mul,hn,mul_one] at hRe
    change 0 < a (transversePoint x)+2*(β (transversePoint x)*fourier (m : ℤ) (x 0)).re
    linarith only [hRe,hContrast (transversePoint x)]
  have hGnonneg (y : TransverseCell) (v : TransversePhase) :
      0 ≤ ∑ i, ∑ j, G y i j*(v i*v j) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hGpos y v hv).le
  have hThin := uniformTransverseThinBand_of_product_chart η ζ hη hζ hl hr G hGc hGsym hGnonneg
    C hCsym hc₀ hC hG
  obtain ⟨g,hg,hAvoid⟩ := exists_uniform_transverseWeak_phase_avoidance (ι := Unit) G hGc hGsym hGpos hThin
  have homit (E : ℝ) : ∃ b, ¬ TransversePresent G b E := by
    obtain ⟨b,_,h⟩ := hAvoid (fun _ => 0) (fun _ => E)
    have hh := h () E (mem_Icc.mpr ⟨sub_le_self _ hg.le,le_add_of_nonneg_right hg.le⟩)
    refine ⟨b,fun he => hh ?_⟩
    simpa only [add_zero] using (Class35.transversePresent_iff_transverseWeakPresent G hGc b E).mp he
  have hAnchor := Class35.closedSlopeAxialHarmonic_noFlatOn_of_transverse_omission m hm a ha β hβ
    hContrast G hGc hGsym hGpos c hp hs univ (fun E _ => homit E)
  exact (closedSlope_stability_and_finiteExceptions_of_admissible_transverse_chart η ζ hη hζ hl hr
    G hGc hGsym hGpos C hCsym hG hc₀ hC c hp hs α hα hPos).1 hAnchor

end PeriodicAcoustic.Class40



