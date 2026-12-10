import PeriodicAcoustic.Class37LayeredShearedPhase
import PeriodicAcoustic.Class37LayeredCompression

/-! Finite-section estimates transfer to the physical phase-cell measure
when the weak layer reduction places each true incidence in a channel. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class37

private def eventualLayeredIncidence (B : ℕ → Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | ∀ᶠ n in atTop, z ∈ B n}

private theorem eventualLayeredIncidence_measurable (B : ℕ → Set (ℝ × ℝ))
    (hB : ∀ n, MeasurableSet (B n)) : MeasurableSet (eventualLayeredIncidence B) := by
  have h : eventualLayeredIncidence B = ⋃ N, ⋂ n ≥ N, B n := by
    ext z
    simp only [eventualLayeredIncidence, mem_ofPred_eq,eventually_atTop,mem_iUnion,mem_iInter]
  rw [h]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hB n

/-- A physical bad phase can be certified by eventual finite-section
incidence in any transformed channel. The physical incidence set need
not be measurable independently of the finite-section model. -/
theorem volume_layered_phases_le_of_eventual_finite_incidence {p : ℝ} (hp : 0 < p)
    (s : ℝ → ℝ) (hs : Measurable s) (K : Set (Fin 2 → ℝ))
    (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ n, MeasurableSet (B n)) (C : ℝ≥0∞)
    (hfinite : ∀ n, ((volume.restrict (Ioc 0 p)).prod volume) (B n) ≤ C)
    (hphysical : ∀ b ∈ K, b 0 ∈ Ioc 0 p ∧ b 1 ∈ Ioc 0 p ∧ ∃ j l : ℤ,
      let q := b 0+p*(j : ℝ)
      let η := b 1+p*(l : ℝ)+s q
      η ∈ Ioc 0 p ∧ ∀ᶠ n in atTop, (η,q) ∈ B n) : volume K ≤ C := by
  let H := eventualLayeredIncidence B
  have hH : MeasurableSet H := eventualLayeredIncidence_measurable B hB
  have hHle : ((volume.restrict (Ioc 0 p)).prod volume) H ≤ C :=
    measure_le_of_eventual_finite_incidence _ H B C (fun _ hz => hz) hfinite
  let T : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hT : MeasurePreserving T volume volume := volume_preserving_finTwoArrow ℝ
  have hfold := shearedLayeredPhaseBad_measurable p s hs hH
  have hsub : K ⊆ T ⁻¹' shearedLayeredPhaseBad p s H := by
    intro b hb
    obtain ⟨h₀,h₁,j,l,hη,hinc⟩ := hphysical b hb
    exact mem_shearedLayeredPhaseBad_of_channel s h₀ h₁ j l hη hinc
  calc
    volume K ≤ volume (T ⁻¹' shearedLayeredPhaseBad p s H) := measure_mono hsub
    _ = volume (shearedLayeredPhaseBad p s H) := hT.measure_preimage hfold.nullMeasurableSet
    _ ≤ _ := (volume_shearedLayeredPhaseBad_le hp s hs hH).trans hHle

end PeriodicAcoustic.Class37

