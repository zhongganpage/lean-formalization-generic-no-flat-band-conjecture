import PeriodicAcoustic.Class39FiniteTrigonometricNoFlat
import PeriodicAcoustic.Class39SlowRepetitionFiniteFourier
import PeriodicAcoustic.Class39PeriodBreakingNoFlat

/-! The explicit period-breaking perturbation can be kept in the native
finite Fourier class, even for a variable diagonal transverse block. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Trigonometric physical examples at each prescribed positive transverse
scale can also be chosen with no smaller pure transverse period. -/
theorem exists_periodBreaking_trigTensor_independentRepetition_noFlatOn_univ
    (α : Cell → ℝ) (a : Fin 2 → UnitAddCircle → ℝ) {c : ℝ} (hc : 0 < c)
    (hα : HasFiniteCharacterExpansion (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (ha : ∀ i, HasFiniteCharacterExpansion (fun x : UnitAddTorus (Fin 1) => (a i (x 0) : ℂ)))
    (hapos : ∀ i t, 0 < a i t) :
    ∃ δ > 0, ∀ᶠ r : ℕ in atTop, ∃ T : TrigTensor,
      let α' := α ∘ transverseCoverCell r + transverseFundamentalPerturbation δ
      T.field = stationaryField α' (independentTransverseConductivity (fun i t => c*a i t)) 0 ∧
      NoFlatOn T.field univ ∧ (∀ x, 0 < α' x) ∧
      ∀ v : Cell, v 0 = 0 → (∀ x, α' (x+v) = α' x) → v = 0 := by
  let a' (i : Fin 2) (t : UnitAddCircle) := c*a i t
  have ha' (i : Fin 2) : HasFiniteCharacterExpansion (fun x : UnitAddTorus (Fin 1) => (a' i (x 0) : ℂ)) := by
    simpa only [a',Complex.ofReal_mul] using (ha i).const_mul (c : ℂ)
  have hs (i : Fin 2) : ContDiff ℝ ∞ (fun t : ℝ => a' i (t : UnitAddCircle)) := by
    have hs' := (ha' i).smooth_lift.comp (contDiff_pi.mpr (fun _ : Fin 1 => contDiff_id))
    exact Complex.reCLM.contDiff.comp hs'
  have hp (i : Fin 2) (t : UnitAddCircle) : 0 < a' i t := mul_pos hc (hapos i t)
  obtain ⟨η,ζ,C,γ,hη,hζ,hl,hr,_,hGsym,_,hCsym,hγ,hC,hG⟩ :=
    exists_independent_transverseOpticalCharts a' hs hp
  obtain ⟨δ,hδ,hResult⟩ := exists_periodBreaking_fundamentals_noFlatOn_univ_of_transverse_product_chart_repetition
    η ζ hη hζ hl hr (independentTransverseConductivity a') C hCsym hG hγ hC α hα.smooth_lift hαpos
  have hGfinite (i j : Fin 2) :
      HasFiniteCharacterExpansion (fun y => (independentTransverseConductivity a' y i j : ℂ)) := by
    by_cases hij : i = j
    · subst j
      simpa only [independentTransverseConductivity,Matrix.diagonal_apply_eq] using
        HasFiniteCharacterExpansion.coordinate (f := fun t => (a' i t : ℂ)) (ha' i) i
    · simpa only [independentTransverseConductivity,Matrix.diagonal_apply_ne _ hij,Complex.ofReal_zero] using
        (finiteCharacterExpansion_const (d := Fin 2) 0)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hResult,eventually_ge_atTop (1 : ℕ)] with r hR hr
  obtain ⟨T,hT⟩ := exists_trigTensor_periodBreakingRepetition α (independentTransverseConductivity a')
    hGsym hα hGfinite hr δ
  refine ⟨T,hT,?_,hR.2.1,hR.2.2⟩
  rw [hT]
  exact hR.1

end PeriodicAcoustic.Class39
