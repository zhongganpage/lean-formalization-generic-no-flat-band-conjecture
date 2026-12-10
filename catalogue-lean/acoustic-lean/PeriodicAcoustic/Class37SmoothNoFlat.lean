import PeriodicAcoustic.Class37CentralPanelGap
import PeriodicAcoustic.Class37SmoothExteriorEstimate
import PeriodicAcoustic.Class37AxialDerivativeEnvelope
import PeriodicAcoustic.Class37ShearAxialMomentum

/-! Strong transverse diffusion excludes flat energies for arbitrary
smooth positive axial profiles, with thresholds uniform in closed slopes. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem smooth_iterate_axial_scalarMomentum {f : Cell → ℂ}
    (hf : SmoothPeriodicScalar f) (p : ℕ) : SmoothPeriodicScalar ((scalarMomentum 0)^[p] f) := by
  induction p with
  | zero => exact hf
  | succ p ih =>
      rw [Function.iterate_succ_apply']
      exact smooth_scalarMomentum ih 0

/-- The common derivative envelope controls every sheared profile at
each imaginary height between one and the first retained exterior scale. -/
theorem uniformLinkedOuterGap_of_axial_derivative_budget
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a A₀ A₄ : ℝ} (ha : 0 < a) (hfloor : ∀ x : Cell, a ≤ α x)
    (hA₀ : 0 ≤ A₀) (hA₄ : 0 ≤ A₄) (h₀ : ∀ x : Cell, |α x| ≤ A₀)
    (h₄ : ∀ x : Cell, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ A₄)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (N : ℕ) {τ : ℝ} (hτ₁ : 1 ≤ τ) (hτN : τ ≤ (N : ℝ)+1)
    (hN : let e := axialDerivativeEnvelope A₀ A₄
      axialSameSignError N e + (∑' j, axialOuterCrossEnvelope N e j) ≤ a)
    (ψ : Cell → ℝ) (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    UniformLinkedOuterGap (transportedAxialProfile α ψ) (transportedAxialProfile_continuous α ψ hs hψ)
      G hG N ((τ : ℂ)*Complex.I) (a*τ*(2*Real.pi*((N : ℝ)+1))) outerAxialSign := by
  let e := axialDerivativeEnvelope A₀ A₄
  let β := transportedAxialProfile α ψ
  let hβ := transportedAxialProfile_continuous α ψ hs hψ
  let hsβ := transportedAxialProfile_periodicSmooth α ψ hs hψ
  have he : ∀ j, 0 ≤ e j := axialDerivativeEnvelope_nonneg hA₀ hA₄
  have hFirst : Summable (fun j : ℤ => |(j : ℝ)| * e j) := by
    simpa only [pow_one] using summable_axialDerivativeEnvelope_moment hA₀ hA₄ (p := 1) (by decide)
  have hSecond : Summable (fun j : ℤ => |(j : ℝ)|^2*e j) :=
    summable_axialDerivativeEnvelope_moment hA₀ hA₄ (p := 2) le_rfl
  have hβFloor (x : Cell) : a ≤ β x := hfloor (displacementMap (shearDisplacement ψ) x)
  have hβ₀ (x : Cell) : |β x| ≤ A₀ := h₀ (displacementMap (shearDisplacement ψ) x)
  have hβ₄ (x : Cell) : ‖((scalarMomentum 0)^[4] (fun y => (β y : ℂ))) x‖ ≤ A₄ :=
    iterate_scalarMomentum_zero_shear_norm_le (fun y => (α y : ℂ)) hp 4 h₄ x
  have hT (r m : ℤ) {v w : CellL2} (hv : AxialL2SupportedOn ({r} : Set ℤ) v)
      (hw : AxialL2SupportedOn ({m} : Set ℤ) w) :
      ‖inner ℂ v (axialProfileMultiplier β hβ w)‖ ≤ e (r-m)*‖v‖*‖w‖ :=
    axialProfileMultiplier_inner_le_axialDerivativeEnvelope β hβ hsβ hβ₀ hβ₄ r m hv hw
  let Q := ∑' j, axialOuterCrossEnvelope N e j
  have hQ : 0 ≤ Q := tsum_nonneg fun j => by
    unfold axialOuterCrossEnvelope
    split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (he j)
    · exact le_rfl
  have hτ₀ : 0 ≤ τ := zero_le_one.trans hτ₁
  change axialSameSignError N e + Q ≤ a at hN
  have hmargin : a*τ ≤ τ*(2*a-axialSameSignError N e)-Q := by
    have h₁ := mul_le_mul_of_nonneg_left hN hτ₀
    have h₂ : Q ≤ τ*Q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ₁ hQ
    linarith only [h₁,h₂]
  intro R _ b c E u hu
  have hsym (y : TransverseCell) (i j : Fin 2) :
      scaleTransverseTensor G R y i j = scaleTransverseTensor G R y j i := by
    change R*G y i j = R*G y j i
    rw [hGsym]
  have hsign := stationaryField_outerSign_im_lower_of_lag_envelope β hβ hβFloor
    e he hFirst hSecond hT (scaleTransverseTensor G R) hsym b c
    (scaledStationaryFieldBounded β hβ G hG R c)
    (transverseReferenceBounded _ (scaleTransverseTensor_continuous G hG R) c)
    E hτ₀ hτN ((mul_nonneg ha.le hτ₀).trans hmargin) hu
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmargin (by positivity : 0 ≤ 2*Real.pi*((N : ℝ)+1)))
    (sq_nonneg ‖formGraphValue 0 u‖)).trans hsign

private theorem closedSlopeField_smooth_of_centralGaps
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hcenter : ∀ N : ℕ, ∃ g > 0, ∀ (c : TransversePhase) (E : ℝ),
      ∃ b, CentralReferenceWeakGap G hG N b c E g) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  have hα : Continuous α := Complex.continuous_re.comp hs.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hα.continuousOn
  let a := α x₀
  let f : C(Cell,ℂ) := ⟨fun x => (α x : ℂ),hs.continuous⟩
  let d : C(Cell,ℂ) := ⟨(scalarMomentum 0)^[4] f,(smooth_iterate_axial_scalarMomentum hs 4).continuous⟩
  let e := axialDerivativeEnvelope ‖f‖ ‖d‖
  have ha : 0 < a := hαpos x₀
  have he : ∀ j, 0 ≤ e j := axialDerivativeEnvelope_nonneg (norm_nonneg f) (norm_nonneg d)
  have hFirst : Summable (fun j : ℤ => |(j : ℝ)| * e j) := by
    simpa only [pow_one] using summable_axialDerivativeEnvelope_moment
      (norm_nonneg f) (norm_nonneg d) (p := 1) (by decide)
  obtain ⟨N,hN⟩ := exists_smooth_outer_budget_le e he hFirst ha
  obtain ⟨g,hg,hcentral⟩ := hcenter N
  let κ := a*(2*Real.pi*((N : ℝ)+1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have houter (ψ : Cell → ℝ) (hp : TransverseFunction ψ)
      (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
      UniformLinkedOuterGap (transportedAxialProfile α ψ) (transportedAxialProfile_continuous α ψ hs hψ)
        G hG N Complex.I κ outerAxialSign := by
    have hf (x : Cell) : |α x| ≤ ‖f‖ := by
      simpa only [f,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs] using f.norm_coe_le_norm x
    simpa only [Complex.ofReal_one,one_mul,mul_one,κ] using
      uniformLinkedOuterGap_of_axial_derivative_budget α hs ha (fun x => hmin (mem_univ x))
        (norm_nonneg f) (norm_nonneg d) hf d.norm_coe_le_norm G hG hGsym
        N (τ := 1) le_rfl (le_add_of_nonneg_left (Nat.cast_nonneg _)) hN ψ hp hψ
  have hS (u : formGraph 0) (hu : axialBandGraphProjection N u = 0) :
      axialBandGraphProjection N (outerAxialSign u) = 0 ∧
        ‖formGraphValue 0 (outerAxialSign u)‖ ≤ ‖formGraphValue 0 u‖ :=
    ⟨outerAxialSign_preserves_outer hu,(outerAxialSign_value_norm hu).le⟩
  let B := smoothAxialSupBudget N Complex.I α hs
  have hB : 0 ≤ B := by dsimp [B,smoothAxialSupBudget]; positivity
  have hR₀ : 0 ≤ (B+B^2/κ)/g := div_nonneg (by positivity) hg.le
  exact ⟨1+(B+B^2/κ)/g,add_pos_of_pos_of_nonneg one_pos hR₀,fun R hR =>
    closedSlopeField_allEnergy_of_strongTransverse α hs hαpos G hG hGsym hGpos N Complex.I outerAxialSign
      hg hκ hcentral hS houter R ((le_add_of_nonneg_left zero_le_one).trans_lt hR)⟩

/-- The strong-transverse exclusion theorem for arbitrary positive smooth
axial profiles and any transverse matrix satisfying the thin-band
measure hypothesis. The threshold is uniform in the entire closed slope. -/
theorem closedSlopeField_allEnergy_noFlat_of_smooth_of_thinBand
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hsmall : UniformTransverseThinBand G) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  apply closedSlopeField_smooth_of_centralGaps α hs hαpos G hG hGsym hGpos
  intro N
  obtain ⟨g,hg,h⟩ := exists_uniform_centralReferenceWeakGap_of_thinBand N G hG hGsym hGpos hsmall
  refine ⟨g,hg,fun c E => ?_⟩
  obtain ⟨b,_,hb⟩ := h c E
  exact ⟨b,hb⟩

/-- Constant positive definite transverse tensors give the all-energy
conclusion for every positive smooth axial profile and closed slope. -/
theorem closedSlopeField_allEnergy_noFlat_of_smooth_constantTransverse
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : ∀ i j, C i j = C j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor (fun _ => C) R) c ψ) E := by
  apply closedSlopeField_smooth_of_centralGaps α hs hαpos (fun _ => C)
    (fun _ _ => continuous_const) (fun _ => hC) (constantTransverse_pointwisePositive C ha hell)
  intro N
  have hdet := (transverseQuadratic_floor_diagonal_det_pos C hC ha hell).2
  refine ⟨constantTransverseCentralRadius N C,constantTransverseCentralRadius_pos N C hdet,fun c E => ?_⟩
  obtain ⟨b,_,hb⟩ := exists_constantTransverse_centralReferenceWeakGap N C hC ha hell c E
  exact ⟨b,hb⟩

end PeriodicAcoustic.Class37
