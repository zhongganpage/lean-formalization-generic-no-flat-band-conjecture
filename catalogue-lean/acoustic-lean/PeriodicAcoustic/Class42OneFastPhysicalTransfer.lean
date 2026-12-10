import PeriodicAcoustic.Class42OneFastPhysicalRate
import PeriodicAcoustic.Class42WoundAllEnergyTransfer

/-! Compact omission and the final all-energy transfer in the literal
one-fast winding, allowing ellipticity only on the tail of the family. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A compact nonnegative omission window persists at a fixed finite
panel of original Cartesian phases for the one-fast winding. -/
theorem exists_oneFast_finite_omitting_panel_of_eventual_elliptic
    (A₀ : Field) (hA₀ : ∀ i j, Continuous fun x => A₀ x i j)
    (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (hAx₀ : SmoothPeriodicScalar (fun x => (A₀ x 0 0 : ℂ)))
    (hStatic : ∀ t : ℝ, ∀ x : Cell, ∀ i j, ¬ (i = 0 ∧ j = 0) →
      A₀ (x + coordinateShift 0 t) i j = A₀ x i j)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {a : ℝ} (ha : 0 < a) (hell₀ : RealElliptic A₀ a)
    (hell : ∀ᶠ N : ℕ in atTop, RealElliptic (oneFastWoundField A₀ β N) a)
    (I : Set ℝ) (hI : IsCompact I) (hI₀ : I ⊆ Ici 0) (hbase : NoFlatOn A₀ I) :
    ∃ F : Finset Phase, ∀ᶠ N : ℕ in atTop, ∀ E ∈ I, ∃ k ∈ F, ¬ Present (oneFastWoundField A₀ β N) k E := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hell
  have hSmooth := oneFastProfile_smooth hβ
  have hMean' := oneFastProfile_mean (fastTorusProjection_quotient.continuous_iff.mpr hβ.continuous) hMean
  have hEll (N : ℕ) : RealElliptic (woundAxialField A₀ (translatedFastProfile M (oneFastProfile β)) N) a := by
    rw [translatedFastProfile_woundField,← oneFastWoundField_eq_woundAxialField]
    exact hM (N+M) (by omega)
  obtain ⟨F,hF⟩ := exists_wound_original_coordinate_finite_omitting_panel A₀ hA₀ hs₀ hAx₀ hStatic
    _ (translatedFastProfile_smooth M hSmooth) (translatedFastProfile_mean M hMean')
    ha hell₀ hEll I hI hI₀ hbase
  obtain ⟨K,hK⟩ := eventually_atTop.mp hF
  refine ⟨F,?_⟩
  filter_upwards [eventually_ge_atTop (K+M)] with N hN
  have h := hK (N-M) (by omega)
  rw [translatedFastProfile_woundField,show N-M+M = N by omega,← oneFastWoundField_eq_woundAxialField] at h
  exact h

/-- A common high-energy omission window for the one-fast windings gives
all-energy omission, using the original compact window and exact tail floor. -/
theorem eventually_noFlatOn_oneFast_wound_of_uniformHighEnergy
    (A₀ : Field) (hA₀ : ∀ i j, Continuous fun x => A₀ x i j)
    (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (hAx₀ : SmoothPeriodicScalar (fun x => (A₀ x 0 0 : ℂ)))
    (hStatic : ∀ t : ℝ, ∀ x : Cell, ∀ i j, ¬ (i = 0 ∧ j = 0) →
      A₀ (x + coordinateShift 0 t) i j = A₀ x i j)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {a : ℝ} (ha : 0 < a) (hell₀ : RealElliptic A₀ a)
    (hell : ∀ᶠ N : ℕ in atTop, RealElliptic (oneFastWoundField A₀ β N) a)
    (hbase : NoFlatOn A₀ univ)
    (hHigh : ∃ T : ℝ, ∀ᶠ N : ℕ in atTop, NoFlatOn (oneFastWoundField A₀ β N) (Ici T)) :
    ∀ᶠ N : ℕ in atTop, NoFlatOn (oneFastWoundField A₀ β N) univ := by
  obtain ⟨T,hT⟩ := hHigh
  obtain ⟨_,hCompact⟩ := exists_oneFast_finite_omitting_panel_of_eventual_elliptic A₀ hA₀ hs₀ hAx₀ hStatic
    β hβ hMean ha hell₀ hell (Icc 0 (max 0 T)) isCompact_Icc
    (fun _ h => h.1) (fun E _ => hbase E (mem_univ E))
  have hA (N : ℕ) : BoundedField (oneFastWoundField A₀ β N) :=
    continuous_boundedField (oneFastWoundField_continuous A₀ hA₀ β hβ N)
  filter_upwards [hT,hCompact,hell] with N hN hC hNEll
  intro E _
  by_cases hn : E < 0
  · exact ⟨0,fun h => hn.not_ge (present_nonneg ha.le (hA N) hNEll h)⟩
  by_cases hET : T ≤ E
  · exact hN E hET
  · obtain ⟨k,_,hk⟩ := hC E ⟨le_of_not_gt hn,(le_of_not_ge hET).trans (le_max_right _ _)⟩
    exact ⟨k,hk⟩

end PeriodicAcoustic.Class42
