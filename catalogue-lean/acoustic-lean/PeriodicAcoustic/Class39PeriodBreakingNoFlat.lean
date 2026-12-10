import PeriodicAcoustic.Class39VariableTransverseRepeatTolerance
import PeriodicAcoustic.Class39TransverseCoordinatePeriodBreaking

/-! An explicit slow transverse correction removes the short transverse
periods while preserving all-energy omission for sufficiently fast
repetition. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A fixed positive amplitude can be used at every repetition index.
The resulting tensor is eventually free of flat energies and its axial
coefficient has no nonzero pure transverse period on the marked torus. -/
theorem exists_periodBreaking_fundamentals_noFlatOn_univ_of_transverse_product_chart_repetition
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
    ∃ a > 0, ∀ᶠ j : ℕ in atTop,
      let α' := α ∘ transverseCoverCell j + transverseFundamentalPerturbation a
      NoFlatOn (stationaryField α' G 0) univ ∧
      (∀ x, 0 < α' x) ∧
      ∀ v : Cell, v 0 = 0 → (∀ x, α' (x+v) = α' x) → v = 0 := by
  obtain ⟨ε,hε,hRadius⟩ := exists_smallError_radius_of_transverse_product_chart_repetition
    η ζ hη hζ hl hr G C hCsym hG hc₀ hC α hα hpos
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hαc.continuousOn
  let a := min (ε/4) (α x₀/4)
  have ha : 0 < a := lt_min (by positivity) (div_pos (hpos x₀) (by norm_num))
  have hBudget : AxialDerivativesBounded 4 ε (transverseFundamentalPerturbation a) := by
    intro n hn x
    refine (transverseFundamentalPerturbation_axialBudget a 4 n hn x).trans ?_
    rw [abs_of_pos ha]
    have ha' : a ≤ ε/4 := min_le_left _ _
    linarith only [hε,ha']
  refine ⟨a,ha,?_⟩
  filter_upwards [hRadius (fun _ => transverseFundamentalPerturbation a)
    (fun _ => transverseFundamentalPerturbation_smooth a) (fun _ => hBudget),
    eventually_ge_atTop (2 : ℕ)] with j hj htwo
  refine ⟨hj,?_,?_⟩
  · intro x
    have h₀ := hmin (mem_univ (transverseCoverCell j x))
    have hv := (abs_le.mp (transverseFundamentalPerturbation_axialBudget a 0 0 le_rfl x)).1
    rw [abs_of_pos ha] at hv
    change -(2*a) ≤ transverseFundamentalPerturbation a x at hv
    change 0 < α (transverseCoverCell j x) + transverseFundamentalPerturbation a x
    have ha' : a ≤ α x₀/4 := min_le_right _ _
    linarith only [show α x₀ ≤ α (transverseCoverCell j x) from h₀,hv,ha',hpos x₀]
  · exact fun v hv₀ hv => transverseCover_add_fundamentals_no_short_period α hαc htwo ha.ne' v hv₀ hv

end PeriodicAcoustic.Class39
