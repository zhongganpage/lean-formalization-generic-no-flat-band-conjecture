import PeriodicAcoustic.Class20TiltThresholdSummability
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! A single positive threshold scale leaves a positive-measure set of
tilts simultaneously retained at every stage and nonzero shift. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PeriodicAcoustic.Class20

theorem exists_pos_measure_retainedTilt
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (M K : ℝ) (hM : 0 < M) (hD : ENNReal.ofReal M ≤ μ D) (hK : 0 ≤ K)
    (excluded : ℝ → ℕ → Index → Set X)
    (hBad : ∀ γ > 0, ∀ j g, g ≠ 0 →
      μ (excluded γ j g) ≤ ENNReal.ofReal (K*γ*tiltStageShiftWeight (j,g))) :
    ∃ γ > 0, 0 < μ {x ∈ D | ∀ j g, g ≠ 0 → x ∉ excluded γ j g} := by
  classical
  obtain ⟨γ,hγ,hBudget⟩ := exists_tiltThreshold_tsum_lt M K hM hK
  let B (p : ℕ × Index) := if p.2 = 0 then ∅ else excluded γ p.1 p.2
  let U := ⋃ p, B p
  let G := {x ∈ D | ∀ j g, g ≠ 0 → x ∉ excluded γ j g}
  have hB (p : ℕ × Index) : μ (B p) ≤ ENNReal.ofReal (K*γ*tiltStageShiftWeight p) := by
    by_cases hp : p.2 = 0
    · simp only [B,ite_eq_left hp,measure_empty,zero_le]
    · exact (show μ (if p.2 = 0 then ∅ else excluded γ p.1 p.2) ≤ _ by
        rw [ite_eq_right hp]
        exact hBad γ hγ p.1 p.2 hp)
  have hU : μ U < μ D := by
    exact ((measure_iUnion_le B).trans (ENNReal.tsum_le_tsum hB)).trans_lt (hBudget.trans_le hD)
  have hCover : D ⊆ G ∪ U := by
    intro x hx
    by_cases hU' : x ∈ U
    · exact Or.inr hU'
    · refine Or.inl ⟨hx,fun j g hg hxB => ?_⟩
      apply hU'
      exact Set.mem_iUnion.mpr ⟨(j,g),by simpa only [B,ite_eq_right hg] using hxB⟩
  refine ⟨γ,hγ,?_⟩
  change 0 < μ G
  by_contra! h
  have hzero : μ G = 0 := le_antisymm h zero_le
  have hLe : μ D ≤ μ G+μ U := (measure_mono hCover).trans (measure_union_le _ _)
  rw [hzero,zero_add] at hLe
  exact hU.not_ge hLe

end PeriodicAcoustic.Class20
