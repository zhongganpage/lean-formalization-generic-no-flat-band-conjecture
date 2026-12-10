import PeriodicAcoustic.Class67StationaryMatchedCongruence
import PeriodicAcoustic.ComplexPencilInvertibility

/-! High-energy invertibility of the original matched physical tensor
with an arbitrary stationary smooth transverse metric. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class67

open Class35 Class37 Class43 Class66

attribute [local instance] circleHaarMeasureSpace

private theorem congruence_injective {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] (J P : U →L[ℂ] U) (hJ : Function.Bijective J) (hP : Function.Injective P) :
    Function.Injective (J.adjoint.comp (P.comp J)) := by
  have hJAdj : Function.Injective J.adjoint := by
    intro u v huv
    apply ext_inner_left ℂ
    intro x
    obtain ⟨w,rfl⟩ := hJ.2 x
    rw [← J.adjoint_inner_right, ← J.adjoint_inner_right, huv]
  exact hJAdj.comp (hP.comp hJ.1)

/-- The original physical pencil with the literal stationary metric is
invertible at the source linked phase, uniformly in the real
transverse phase. -/
theorem exists_stationaryMatched_isUnit_highEnergy_of_gauge
    (α f : Cell → ℝ) (γ : ℝ) (hγ : 0 < γ) (hα : ∀ x, 0 < α x)
    (hDensity : ∀ x, f x^2 = 1 + γ * α x) (hfPos : ∀ x, 1 ≤ f x)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hb : Continuous fun x => matchedAxialCoefficient (α x) γ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j)) (hGs : ∀ y i j, G y i j = G y j i)
    (c : Fin 2 → ℝ) (hA : BoundedField (stationaryMatchedField α G c γ))
    (hB : BoundedField (stationaryField (fun x => matchedAxialCoefficient (α x) γ) G c))
    (e : ℝ) (he : 0 < e) (hEll : RealElliptic (stationaryMatchedField α G c γ) e)
    (p : Fin 3 → Cell → ℂ) (hp : ∀ i, SmoothPeriodicScalar (p i))
    (hFlux : ∀ i, scalarPhysicalFlux (stationaryField (fun x => matchedAxialCoefficient (α x) γ)
      G c) f i =ᵐ[volume] p i) (τ₀ δ : ℝ) (hδ : 0 < δ)
    (hHalf : AxialHalfGap (fun x => matchedAxialCoefficient (α x) γ) hb (1/2) δ)
    (hSum : Summable (fun j => oppositeLagWeight (τ₀ / (2 * Real.pi)) j *
      axialSliceEnvelope (fun x => matchedAxialCoefficient (α x) γ) hb j)) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ E ≥ E₀, ∀ β : Fin 2 → ℝ,
      IsUnit (complexFormPencil (stationaryMatchedField α G c γ) hA E
        (complexLinkedPhase β c ((Real.pi : ℂ) + Complex.I * (matchedHeight τ₀ γ E : ℝ)))) := by
  let b := fun x => matchedAxialCoefficient (α x) γ
  let K := oppositeBudget b hb (τ₀ / (2 * Real.pi))
  obtain ⟨W, hCong⟩ := exists_common_matchedStationary_congruence α f γ hγ.le hα
    hDensity hfPos hf hb G hGc hGs c hA hB p hp hFlux τ₀
  obtain ⟨E₀, hE₀, hGap⟩ := exists_uniform_stationaryMatchedGraph_injective δ K ‖W‖ γ hδ
    (oppositeBudget_nonneg b hb _) (norm_nonneg _) hγ
  have h0 : BoundedField (stationaryField 0 G c) :=
    continuous_boundedField (stationaryField_continuous 0 G c continuous_const hGc)
  refine ⟨E₀,hE₀,fun E hE β => ?_⟩
  obtain ⟨J,hJ,hC⟩ := hCong E (hE₀.trans hE) β
  have hP := hGap b hb G hGs c hB h0 γ τ₀ le_rfl W le_rfl hHalf hSum le_rfl E hE β
  apply (isUnit_complexFormPencil_iff_omitted _ hA he hEll _ _).mpr
  rintro ⟨v,hv,hEq⟩
  have hi : Function.Injective (complexFormPencil (stationaryMatchedField α G c γ) hA E
      (complexLinkedPhase β c ((Real.pi : ℂ) + Complex.I * (matchedHeight τ₀ γ E : ℝ)))) := by
    rw [← hC]
    exact congruence_injective _ _ hJ hP
  exact hv (hi (hEq.trans (map_zero _).symm))

private theorem stationaryField_smooth_entry (b : Cell → ℝ)
    (hb : ContDiff ℝ ∞ (b ∘ torusProjection))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun z : Phase => G (transversePoint (torusProjection z)) i j))
    (c : Fin 2 → ℝ) (i j : Fin 3) :
    SmoothPeriodicScalar (fun x => (stationaryField b G c x i j : ℂ)) := by
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.add
  · by_cases hij : i = 0 ∧ j = 0
    · change ContDiff ℝ ∞ (fun x : Phase => b (torusProjection x)) at hb
      simpa [hij] using hb
    · simpa only [hij, ite_false] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase => (0 : ℝ)))
  · exact ContDiff.sum (fun l _ => ContDiff.sum (fun m _ =>
      (contDiff_const.mul (hG l m)).mul contDiff_const))

private theorem realAxialIterate_continuous (b : Cell → ℝ)
    (hb : SmoothPeriodicScalar (fun x => (b x : ℂ))) (k : ℕ) :
    Continuous ((realCoordinateDeriv 0)^[k] b) := by
  have hs : SmoothPeriodicScalar (fun x => (((realCoordinateDeriv 0)^[k] b) x : ℂ)) := by
    induction k with
    | zero => exact hb
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← coordinateDeriv_ofReal _ ih 0]
      exact ih.coordinateDerivative 0
  exact Complex.continuous_re.comp hs.continuous

/-- A smooth matched axial profile and smooth positive stationary
metric need only the two axial sign compression tests. -/
theorem exists_stationaryMatched_isUnit_highEnergy
    (α : Cell → ℝ) (hα : ∀ x, 0 < α x)
    (hαs : ContDiff ℝ ∞ (α ∘ torusProjection))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGs : ∀ i j, ContDiff ℝ ∞ (fun z : Phase => G (transversePoint (torusProjection z)) i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) (γ τ₀ δ : ℝ) (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hδ : 0 < δ)
    (hHalf : ∀ hb, AxialHalfGap (fun x => matchedAxialCoefficient (α x) γ) hb (1/2) δ) :
    ∃ (hA : BoundedField (stationaryMatchedField α G c γ)) (e : ℝ),
      0 < e ∧ RealElliptic (stationaryMatchedField α G c γ) e ∧ ∃ E₀ : ℝ, 0 ≤ E₀ ∧
      ∀ E ≥ E₀, ∀ β : Fin 2 → ℝ,
      IsUnit (complexFormPencil (stationaryMatchedField α G c γ) hA E
        (complexLinkedPhase β c ((Real.pi : ℂ) + Complex.I * (matchedHeight τ₀ γ E : ℝ)))) := by
  let q (x : Cell) := 1 + γ * α x
  let b (x : Cell) := matchedAxialCoefficient (α x) γ
  let f (x : Cell) := Real.sqrt (q x)
  let B := stationaryField b G c
  have hq : ∀ x, 0 < q x := fun x => matchedScale_pos (hα x) hγ.le
  have hαS : SmoothPeriodicScalar (fun x => (α x : ℂ)) := Complex.ofRealCLM.contDiff.comp hαs
  have hαc : Continuous α := Complex.continuous_re.comp hαS.continuous
  have hqS : ContDiff ℝ ∞ (q ∘ torusProjection) :=
    contDiff_const.add (contDiff_const.mul hαs)
  have hbs : ContDiff ℝ ∞ (b ∘ torusProjection) :=
    hαs.div hqS (fun x => (hq (torusProjection x)).ne')
  have hbs' : SmoothPeriodicScalar (fun x => (b x : ℂ)) := Complex.ofRealCLM.contDiff.comp hbs
  have hb : Continuous b := Complex.continuous_re.comp hbs'.continuous
  have hf : SmoothPeriodicScalar (fun x => (f x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hqS.sqrt (fun x => (hq (torusProjection x)).ne'))
  have hfPos (x : Cell) : 1 ≤ f x := by
    change 1 ≤ Real.sqrt (q x)
    apply Real.le_sqrt_of_sq_le
    dsimp only [q]
    nlinarith only [mul_nonneg hγ.le (hα x).le]
  have hDensity (x : Cell) : f x ^ 2 = 1 + γ * α x := Real.sq_sqrt (hq x).le
  let p (i : Fin 3) := scalarPhysicalFlux B f i
  have hp (i : Fin 3) : SmoothPeriodicScalar (p i) := by
    change ContDiff ℝ ∞ (fun x => ∑ j, (B (torusProjection x) i j : ℂ) *
      scalarMomentum j (fun y => (f y : ℂ)) (torusProjection x))
    apply ContDiff.sum
    intro j _
    exact (stationaryField_smooth_entry b hbs G hGs c i j).mul (smooth_scalarMomentum hf j)
  have hAc := stationaryMatchedField_continuous α hαc G hGc c γ
  have hA : BoundedField (stationaryMatchedField α G c γ) := continuous_boundedField hAc
  have hB : BoundedField B := continuous_boundedField (stationaryField_continuous b G c hb hGc)
  have hBpos : positiveField B :=
    stationaryField_positive b G c (fun x => matchedAxialCoefficient_pos (hα x) hγ.le) hGpos
  have hApos : positiveField (stationaryMatchedField α G c γ) := by
    intro x z hz
    simp_rw [stationaryMatchedField_scale α f γ hγ.le hα hDensity G c]
    change 0 < ∑ i, ∑ j, B x i j * f x^2 * (z i * z j)
    have hEq (i j : Fin 3) :
        B x i j * f x^2 * (z i * z j) = f x^2 * (B x i j * (z i * z j)) := by ring
    simp_rw [hEq, ← Finset.mul_sum]
    exact mul_pos (sq_pos_of_pos (zero_lt_one.trans_le (hfPos x))) (hBpos x z hz)
  obtain ⟨e,he,hEll⟩ := (positiveField_iff_uniform hAc).mp hApos
  obtain ⟨D₀,hD₀,hD₀b⟩ := (isCompact_range hb).isBounded.exists_pos_norm_le
  obtain ⟨D₄,hD₄,hD₄b⟩ :=
    (isCompact_range (realAxialIterate_continuous b hbs' 4)).isBounded.exists_pos_norm_le
  let D := max D₀ D₄
  obtain ⟨_,_,hS⟩ := exists_oppositeBudget_of_smooth (τ₀ / (2 * Real.pi)) (by positivity)
  have hSumm := (hS b hbs' hb D (hD₀.le.trans (le_max_left _ _))
    (fun x => (hD₀b (b x) ⟨x,rfl⟩).trans (le_max_left _ _))
    (fun x => (hD₄b (((realCoordinateDeriv 0)^[4] b) x) ⟨x,rfl⟩).trans (le_max_right _ _))).1
  exact ⟨hA, e, he, hEll, exists_stationaryMatched_isUnit_highEnergy_of_gauge α f γ hγ hα hDensity hfPos
    hf hb G hGc hGsym c hA hB e he hEll p hp (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    τ₀ δ hδ (hHalf hb) hSumm⟩

end PeriodicAcoustic.Class67
