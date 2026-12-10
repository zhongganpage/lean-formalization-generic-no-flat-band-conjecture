import PeriodicAcoustic.Class42WoundPhysicalWindow

/-! The common high-energy cutoff and compact omission panel combine
in the original physical phases. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A high-energy omission window uniform in the winding degree extends
to all energies when the original reference has no flat bands. -/
theorem eventually_noFlatOn_wound_of_uniformHighEnergy
    (A₀ : Field) (hA₀ : ∀ i j, Continuous fun x => A₀ x i j)
    (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (hAx₀ : SmoothPeriodicScalar (fun x => (A₀ x 0 0 : ℂ)))
    (hStatic : ∀ t : ℝ, ∀ x : Cell, ∀ i j, ¬ (i = 0 ∧ j = 0) →
      A₀ (x + coordinateShift 0 t) i j = A₀ x i j)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {a : ℝ} (ha : 0 < a) (hell₀ : RealElliptic A₀ a)
    (hell : ∀ N, RealElliptic (woundAxialField A₀ β N) a)
    (hbase : NoFlatOn A₀ univ)
    (hHigh : ∃ T : ℝ, ∀ᶠ N : ℕ in atTop, NoFlatOn (woundAxialField A₀ β N) (Ici T)) :
    ∀ᶠ N : ℕ in atTop, NoFlatOn (woundAxialField A₀ β N) univ := by
  obtain ⟨T,hT⟩ := hHigh
  obtain ⟨_,hCompact⟩ := exists_wound_original_coordinate_finite_omitting_panel A₀ hA₀ hs₀
    hAx₀ hStatic β hβ hMean ha hell₀ hell (Icc 0 (max 0 T)) isCompact_Icc
    (fun _ h => h.1) (fun E _ => hbase E (mem_univ E))
  have hBound (N : ℕ) : BoundedField (woundAxialField A₀ β N) := by
    have hδ : Continuous (fun x : Cell => β (transverseFastPoint x (N • transversePoint x))) :=
      Complex.continuous_re.comp (transverseFastWinding_smooth hβ N).continuous
    apply continuous_boundedField
    intro i j
    by_cases h : i = 0 ∧ j = 0
    · simp only [woundAxialField, ite_eq_left h]
      exact (hA₀ i j).add hδ
    · simpa only [woundAxialField, ite_eq_right h, add_zero] using hA₀ i j
  filter_upwards [hT,hCompact] with N hN hC
  intro E _
  by_cases hn : E < 0
  · exact ⟨0,fun h => hn.not_ge (present_nonneg ha.le (hBound N) (hell N) h)⟩
  by_cases hET : T ≤ E
  · exact hN E hET
  · obtain ⟨k,_,hk⟩ := hC E ⟨le_of_not_gt hn,(le_of_not_ge hET).trans (le_max_right _ _)⟩
    exact ⟨k,hk⟩

end PeriodicAcoustic.Class42
