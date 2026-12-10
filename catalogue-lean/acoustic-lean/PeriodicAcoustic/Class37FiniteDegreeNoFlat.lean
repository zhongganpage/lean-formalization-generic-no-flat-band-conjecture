import PeriodicAcoustic.Class37CentralPanelGap
import PeriodicAcoustic.Class37ExteriorEstimate

/-! All-energy exclusion for a positive finite-degree axial profile with
strong transverse stiffness. The transverse matrix may vary, provided
its physical weak phase sets satisfy the thin-band measure hypothesis. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem stationaryField_finiteAxialDegree_of_centralGaps
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x) {M : ℕ} (hdegree : AxialProfileDegree M α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hcenter : ∀ N : ℕ, ∃ g > 0, ∀ (c : TransversePhase) (E : ℝ),
      ∃ b, CentralReferenceWeakGap G hG N b c E g) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (E : ℝ),
      ¬ Flat (stationaryField α (scaleTransverseTensor G R) c) E := by
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hα.continuousOn
  obtain ⟨N,_,hN⟩ := exists_uniform_outerSign_lower α hα (hαpos x₀)
    (fun x => hmin (Set.mem_univ x)) hdegree
  obtain ⟨κ,hκ,hgap⟩ := hN 1 one_pos
  obtain ⟨g,hg,hcentral⟩ := hcenter N
  have houter : UniformLinkedOuterGap α hα G hG N Complex.I κ outerAxialSign := by
    intro R _ b c E u hu
    have hsym (y : TransverseCell) (i j : Fin 2) :
        scaleTransverseTensor G R y i j = scaleTransverseTensor G R y j i := by
      change R*G y i j = R*G y j i
      rw [hGsym]
    simpa only [Complex.ofReal_one,one_mul] using hgap (scaleTransverseTensor G R) hsym b c
      (scaledStationaryFieldBounded α hα G hG R c)
      (transverseReferenceBounded _ (scaleTransverseTensor_continuous G hG R) c) E u hu
  have hS (u : formGraph 0) (hu : axialBandGraphProjection N u = 0) :
      axialBandGraphProjection N (outerAxialSign u) = 0 ∧
        ‖formGraphValue 0 (outerAxialSign u)‖ ≤ ‖formGraphValue 0 u‖ :=
    ⟨outerAxialSign_preserves_outer hu,(outerAxialSign_value_norm hu).le⟩
  let B := smoothAxialCouplingBudget N Complex.I α hα hs
  have hB : 0 ≤ B := by dsimp [B,smoothAxialCouplingBudget]; positivity
  have hR₀ : 0 ≤ (B+B^2/κ)/g := div_nonneg (by positivity) hg.le
  exact ⟨1+(B+B^2/κ)/g, add_pos_of_pos_of_nonneg one_pos hR₀, fun R hR =>
    stationaryField_allEnergy_of_strongTransverse α hα hs hαpos G hG hGsym hGpos N Complex.I outerAxialSign
      hg hκ hcentral hS houter R ((le_add_of_nonneg_left zero_le_one).trans_lt hR)⟩

/-- For arbitrary axial contrast and finite axial degree, the uniform
transverse measure condition suffices for all-energy exclusion. -/
theorem stationaryField_allEnergy_noFlat_of_finiteAxialDegree_of_thinBand
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x) {M : ℕ} (hdegree : AxialProfileDegree M α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hsmall : UniformTransverseThinBand G) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (E : ℝ),
      ¬ Flat (stationaryField α (scaleTransverseTensor G R) c) E := by
  apply stationaryField_finiteAxialDegree_of_centralGaps α hα hs hαpos hdegree G hG hGsym hGpos
  intro N
  obtain ⟨g,hg,h⟩ := exists_uniform_centralReferenceWeakGap_of_thinBand N G hG hGsym hGpos hsmall
  refine ⟨g,hg,fun c E => ?_⟩
  obtain ⟨b,_,hb⟩ := h c E
  exact ⟨b,hb⟩

/-- Unconditional all-energy exclusion for the constant transverse
class, with an arbitrary finite axial degree and arbitrary positive
axial contrast. -/
theorem stationaryField_allEnergy_noFlat_of_finiteAxialDegree_constantTransverse
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x) {M : ℕ} (hdegree : AxialProfileDegree M α)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : ∀ i j, C i j = C j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (E : ℝ),
      ¬ Flat (stationaryField α (scaleTransverseTensor (fun _ => C) R) c) E := by
  apply stationaryField_finiteAxialDegree_of_centralGaps α hα hs hαpos hdegree (fun _ => C)
    (fun _ _ => continuous_const) (fun _ => hC) (constantTransverse_pointwisePositive C ha hell)
  intro N
  have hdet := (transverseQuadratic_floor_diagonal_det_pos C hC ha hell).2
  refine ⟨constantTransverseCentralRadius N C,constantTransverseCentralRadius_pos N C hdet,fun c E => ?_⟩
  obtain ⟨b,_,hb⟩ := exists_constantTransverse_centralReferenceWeakGap N C hC ha hell c E
  exact ⟨b,hb⟩

end PeriodicAcoustic.Class37
