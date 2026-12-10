import PeriodicAcoustic.Class37CentralPanelGap
import PeriodicAcoustic.Class37ExteriorEstimate
import PeriodicAcoustic.Class37AxialDegreeShear

/-! For finite axial degree the strong-transverse threshold is uniform
over every smooth periodic closed-slope shear. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem closedSlopeField_finiteAxialDegree_of_centralGaps
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x) {M : ℕ} (hdegree : AxialProfileDegree M α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hcenter : ∀ N : ℕ, ∃ g > 0, ∀ (c : TransversePhase) (E : ℝ),
      ∃ b, CentralReferenceWeakGap G hG N b c E g) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hα.continuousOn
  let a := α x₀
  let A := ‖(⟨fun x => (α x : ℂ),hs.continuous⟩ : C(Cell,ℂ))‖
  have ha : 0 < a := hαpos x₀
  have hA : 0 ≤ A := norm_nonneg _
  obtain ⟨N,hN,hbudget⟩ := exists_outer_weight_error_le A a hA ha M
  obtain ⟨g,hg,hcentral⟩ := hcenter N
  let κ := a*(2*Real.pi*((N : ℝ)+1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have houter (ψ : Cell → ℝ) (hp : TransverseFunction ψ)
      (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
      UniformLinkedOuterGap (transportedAxialProfile α ψ) (transportedAxialProfile_continuous α ψ hs hψ)
        G hG N Complex.I κ outerAxialSign := by
    let β := transportedAxialProfile α ψ
    let hβ := transportedAxialProfile_continuous α ψ hs hψ
    have hβDegree : AxialProfileDegree M β := transportedAxialProfile_degree hs hp hψ hdegree
    have hβFloor (x : Cell) : a ≤ β x :=
      hmin (mem_univ (displacementMap (shearDisplacement ψ) x))
    have hβNorm : ‖axialProfileMultiplier β hβ‖ ≤ A :=
      transportedAxialProfile_multiplier_opNorm_le_sup α ψ hs hψ
    have herr : 0 ≤ finiteAxialWeightError M N := by unfold finiteAxialWeightError; positivity
    have hβBudget : a ≤ 2*a-‖axialProfileMultiplier β hβ‖*finiteAxialWeightError M N := by
      have h := (mul_le_mul_of_nonneg_right hβNorm herr).trans hbudget
      linarith only [h]
    intro R _ b c E u hu
    have hsym (y : TransverseCell) (i j : Fin 2) :
        scaleTransverseTensor G R y i j = scaleTransverseTensor G R y j i := by
      change R*G y i j = R*G y j i
      rw [hGsym]
    have hsign := stationaryField_outerSign_im_lower β hβ hβFloor
      (scaleTransverseTensor G R) hsym b c (scaledStationaryFieldBounded β hβ G hG R c)
      (transverseReferenceBounded _ (scaleTransverseTensor_continuous G hG R) c)
      E (τ := 1) zero_le_one hβDegree hN (ha.le.trans hβBudget) hu
    simp only [Complex.ofReal_one,one_mul] at hsign
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hβBudget (by positivity : 0 ≤ 2*Real.pi*((N : ℝ)+1)))
      (sq_nonneg ‖formGraphValue 0 u‖)).trans hsign
  have hS (u : formGraph 0) (hu : axialBandGraphProjection N u = 0) :
      axialBandGraphProjection N (outerAxialSign u) = 0 ∧
        ‖formGraphValue 0 (outerAxialSign u)‖ ≤ ‖formGraphValue 0 u‖ :=
    ⟨outerAxialSign_preserves_outer hu,(outerAxialSign_value_norm hu).le⟩
  let B := smoothAxialSupBudget N Complex.I α hs
  have hB : 0 ≤ B := by dsimp [B,smoothAxialSupBudget]; positivity
  have hR₀ : 0 ≤ (B+B^2/κ)/g := div_nonneg (by positivity) hg.le
  exact ⟨1+(B+B^2/κ)/g, add_pos_of_pos_of_nonneg one_pos hR₀, fun R hR =>
    closedSlopeField_allEnergy_of_strongTransverse α hs hαpos G hG hGsym hGpos N Complex.I outerAxialSign
      hg hκ hcentral hS houter R ((le_add_of_nonneg_left zero_le_one).trans_lt hR)⟩

/-- The transverse thin-band condition gives one all-energy threshold
that is uniform in both the constant slope and periodic shear. -/
theorem closedSlopeField_allEnergy_noFlat_of_finiteAxialDegree_of_thinBand
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x) {M : ℕ} (hdegree : AxialProfileDegree M α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hsmall : UniformTransverseThinBand G) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  apply closedSlopeField_finiteAxialDegree_of_centralGaps α hα hs hαpos hdegree G hG hGsym hGpos
  intro N
  obtain ⟨g,hg,h⟩ := exists_uniform_centralReferenceWeakGap_of_thinBand N G hG hGsym hGpos hsmall
  refine ⟨g,hg,fun c E => ?_⟩
  obtain ⟨b,_,hb⟩ := h c E
  exact ⟨b,hb⟩

/-- Constant positive definite transverse tensors give unconditional
all-energy exclusion for every closed slope and finite axial profile. -/
theorem closedSlopeField_allEnergy_noFlat_of_finiteAxialDegree_constantTransverse
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x) {M : ℕ} (hdegree : AxialProfileDegree M α)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : ∀ i j, C i j = C j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor (fun _ => C) R) c ψ) E := by
  apply closedSlopeField_finiteAxialDegree_of_centralGaps α hα hs hαpos hdegree (fun _ => C)
    (fun _ _ => continuous_const) (fun _ => hC) (constantTransverse_pointwisePositive C ha hell)
  intro N
  have hdet := (transverseQuadratic_floor_diagonal_det_pos C hC ha hell).2
  refine ⟨constantTransverseCentralRadius N C,constantTransverseCentralRadius_pos N C hdet,fun c E => ?_⟩
  obtain ⟨b,_,hb⟩ := exists_constantTransverse_centralReferenceWeakGap N C hC ha hell c E
  exact ⟨b,hb⟩

/-- A positive scalar profile supplied as a literal finite Fourier
entry needs no separate smoothness or axial degree premise. -/
theorem trigTensor_entry_closedSlopeField_allEnergy_noFlat_constantTransverse
    (T : TrigTensor) (i j : Fin 3) (hpos : ∀ x, 0 < T.field x i j)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : ∀ i j, C i j = C j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField (fun x => T.field x i j) (scaleTransverseTensor (fun _ => C) R) c ψ) E :=
  closedSlopeField_allEnergy_noFlat_of_finiteAxialDegree_constantTransverse
    (fun x => T.field x i j) (T.field_continuous i j)
    (Complex.ofRealCLM.contDiff.comp (T.entry_smooth_lift i j)) hpos
    (trigTensor_entry_axialProfileDegree T i j) C hC ha hell

end PeriodicAcoustic.Class37
