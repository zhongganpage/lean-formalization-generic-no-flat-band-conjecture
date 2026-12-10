import PeriodicAcoustic.Class39VariableTransverseRepetition

/-! Repetition through a transverse optical chart allows an additional
uniformly small axial derivative error in the original coordinates. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem exists_smallError_radius_of_transverse_product_chart_repetition
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hpos : ∀ x, 0 < α x) :
    ∃ ε > 0, ∀ p : ℕ → Cell → ℝ,
      (∀ j, SmoothPeriodicScalar (fun x => (p j x : ℂ))) →
      (∀ j, AxialDerivativesBounded 4 ε (p j)) →
      ∀ᶠ j : ℕ in atTop, NoFlatOn (stationaryField (α ∘ transverseCoverCell j+p j) G 0) univ := by
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hαc.continuousOn
  have ha : ∀ x, α x₀ ≤ α x := fun x => hmin (mem_univ x)
  obtain ⟨B,hB,hBudget⟩ := exists_axialDerivativesBounded_of_smooth hα 4
  refine exists_smallError_radius_noFlatOn_univ_of_transverse_product_chart_C1 atTop
    η ζ hη hζ hl hr G C hCsym hG hc₀ hC
    (transverseHaarReference α) (transverseHaarReference_smooth α hα) (transverseHaarReference_periodic α)
    (fun t => (hpos x₀).trans_le (transverseHaarReference_lower α hαc ha t))
    (fun j => α ∘ transverseCoverCell j) (transverseCoverCell_smooth_profile α hα)
    (hpos x₀) hB (fun j x => ha (transverseCoverCell j x))
    (axialDerivativesBounded_transverseCoverCell hBudget) ?_
  exact transverseTransportedRepetition_modes_C1 η ζ hη hζ hl hr α hα

theorem exists_smallError_radius_of_independent_transverse_repetition
    (a : Fin 2 → UnitAddCircle → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (fun t : ℝ => a i (t : UnitAddCircle)))
    (hapos : ∀ i t, 0 < a i t)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x) :
    ∃ ε > 0, ∀ p : ℕ → Cell → ℝ,
      (∀ j, SmoothPeriodicScalar (fun x => (p j x : ℂ))) →
      (∀ j, AxialDerivativesBounded 4 ε (p j)) →
      ∀ᶠ j : ℕ in atTop, NoFlatOn
        (stationaryField (α ∘ transverseCoverCell j+p j) (independentTransverseConductivity a) 0) univ := by
  obtain ⟨η,ζ,C,γ,hη,hζ,hl,hr,_,_,_,hCsym,hγ,hC,hG⟩ :=
    exists_independent_transverseOpticalCharts a ha hapos
  exact exists_smallError_radius_of_transverse_product_chart_repetition η ζ hη hζ hl hr
    (independentTransverseConductivity a) C hCsym hG hγ hC α hα hαpos

end PeriodicAcoustic.Class39
