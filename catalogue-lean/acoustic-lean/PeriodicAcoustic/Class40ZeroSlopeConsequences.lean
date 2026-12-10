import PeriodicAcoustic.Class40VariableTransverseHighEnergy
import PeriodicAcoustic.Class40ScaleNormalization
import PeriodicAcoustic.Class37TransverseCoordinateThinBand

/-! The zero residual slope case of Class 40 includes all-energy
stability and both finite-exception assertions. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem zero_closedSlopeField_eq_stationary
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) :
    closedSlopeField α G 0 0 = stationaryField α G 0 := by
  funext x i j
  have h (j : Fin 3) : realCoordinateDeriv j (0 : Cell → ℝ) x = 0 := by simp [realCoordinateDeriv]
  simp only [closedSlopeField,h,Pi.zero_apply,add_zero]
  rfl

set_option maxHeartbeats 1800000 in
/-- For any transverse block admitting the fixed product chart, a zero
residual closed slope has the stability and discreteness properties of
Class 40. The transverse scale and axial interpolation use the original
period-one fibres. -/
theorem zeroSlope_stability_and_finiteExceptions_of_transverse_product_chart
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x) :
    (NoFlatOn (stationaryField α G 0) univ →
      ∃ ε > 0, ∀ p : Cell → ℝ, SmoothPeriodicScalar (fun x => (p x : ℂ)) →
        AxialDerivativesBounded 4 ε p → NoFlatOn (stationaryField (α+p) G 0) univ) ∧
    (∀ l u : ℝ, 0 < l → l ≤ u →
      {R ∈ Icc l u | ∃ E, Flat (stationaryField α (scaleTransverseTensor G R) 0) E}.Finite) ∧
    (∀ a : ℝ, 0 < a → (∀ x, a < α x) →
      {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (stationaryField (fun x => a+t*(α x-a)) G 0) E}.Finite) := by
  have hHigh (β : Cell → ℝ) (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)))
      (hβpos : ∀ x, 0 < β x) :
      ∃ ε > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
        SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
        NoFlatOn (closedSlopeField (β+r) G 0 0) (Ioi M) := by
    have hβc : Continuous β := Complex.continuous_re.comp hβ.continuous
    obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
      hβc.continuousOn
    obtain ⟨B,hB,hBudget⟩ := exists_axialDerivativesBounded_of_smooth hβ 4
    obtain ⟨ε,hε,M,hTail⟩ := exists_highEnergy_smallError_noFlatOn_of_transverse_product_chart
      η ζ hη hζ hl hr G C hCsym hG hc₀ hC β hβ (hβpos x₀) hB (fun x => hmin (mem_univ x)) hBudget
    refine ⟨ε,hε,M,fun r hr hb => ?_⟩
    rw [zero_closedSlopeField_eq_stationary]
    exact fun E hE => hTail r hr hb E (mem_Ici.mpr (mem_Ioi.mp hE).le)
  have hGnonneg (y : TransverseCell) (v : TransversePhase) :
      0 ≤ ∑ i, ∑ j, G y i j*(v i*v j) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hGpos y v hv).le
  have hThin := uniformTransverseThinBand_of_product_chart η ζ hη hζ hl hr G hGc hGsym hGnonneg
    C hCsym hc₀ hC hG
  have hFun : TransverseFunction (0 : Cell → ℝ) := fun _ _ _ => rfl
  have hSmooth : ContDiff ℝ ∞ ((0 : Cell → ℝ) ∘ torusProjection) := contDiff_const
  constructor
  · intro hAnchor
    have h := closedSlopeField_allEnergy_of_uniform_highEnergy α (Complex.continuous_re.comp hα.continuous)
      hαpos G hGc hGpos 0 hFun hSmooth (by rwa [zero_closedSlopeField_eq_stationary]) (hHigh α hα hαpos)
    simpa only [zero_closedSlopeField_eq_stationary] using h
  constructor
  · have hlocal := transverseScale_locally_uniform_highEnergy_of_fixedTransverse α hα G 0 0 (by
      intro R hR
      let β : Cell → ℝ := fun x => R⁻¹*α x
      have hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
        simp only [β,Complex.ofReal_mul]
        exact contDiff_const.mul hα
      exact hHigh β hβ (fun x => mul_pos (inv_pos.mpr hR) (hαpos x)))
    have h := transverseScale_flatParameters_finite_of_locally_uniform_highEnergy α hα hαpos
      G hGc hGsym hGpos hThin 0 hFun hSmooth hlocal
    simpa only [zero_closedSlopeField_eq_stationary] using h
  · intro a ha hfloor
    have homit (E : ℝ) : ∃ b, ¬ TransversePresent G b E := by
      obtain ⟨g,hg,hAvoid⟩ := exists_uniform_transverseWeak_phase_avoidance (ι := Unit) G hGc hGsym hGpos hThin
      obtain ⟨b,_,h⟩ := hAvoid (fun _ => 0) (fun _ => E)
      have hh := h () E (mem_Icc.mpr ⟨sub_le_self _ hg.le,le_add_of_nonneg_right hg.le⟩)
      refine ⟨b,fun hp => hh ?_⟩
      simpa only [add_zero] using (transversePresent_iff_transverseWeakPresent G hGc b E).mp hp
    have h := axialInterpolation_flatParameters_finite_of_locally_uniform_highEnergy α hα ha hfloor
      G hGc hGsym hGpos 0 hFun hSmooth homit (by
        intro t ht
        let β : Cell → ℝ := fun x => a+t*(α x-a)
        have hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
          simp only [β,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
          exact contDiff_const.add (contDiff_const.mul (hα.sub contDiff_const))
        exact hHigh β hβ (fun x => add_pos_of_pos_of_nonneg ha (mul_nonneg ht.1 (sub_nonneg.mpr (hfloor x).le))))
    simpa only [zero_closedSlopeField_eq_stationary] using h

end PeriodicAcoustic.Class40
