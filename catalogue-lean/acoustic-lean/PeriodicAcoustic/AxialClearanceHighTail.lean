import PeriodicAcoustic.UniformBoundedPotentialAxialRebase
import PeriodicAcoustic.UniformMeasurableAxialCounting

/-! A finite list of adjustments with bounded-window clearance gives an
all-energy result when the adjusted family already has a common high
energy exclusion. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Bounded-above two-phase clearance and high-energy omission splice
at the specified cutoff for the potential fibre. -/
theorem potential_allEnergy_omission_of_highTail_and_clearance
    {A : Field} {W : CellL2 →L[ℂ] CellL2} {k l : Phase} {H r : ℝ}
    (hr : 0 < r) (hclear : TwoPhasePotentialWindowClearance A W k l (Iic H) r)
    (hhigh : ∀ E > H, ∃ q : Phase, ¬ PresentWithPotential A W q E) :
    ∀ E, ∃ q : Phase, ¬ PresentWithPotential A W q E := by
  intro E
  by_cases hE : E ≤ H
  · rcases hclear E hE with hk | hl
    · exact ⟨k,hk E (by simpa using hr)⟩
    · exact ⟨l,hl E (by simpa using hr)⟩
  · exact hhigh E (lt_of_not_ge hE)

/-- Any sufficiently long finite list contains a choice omitting flat
energies at every energy for each member of a family with a common
high-energy exclusion throughout the admissible parameter set. -/
theorem uniform_axial_finitePanel_allEnergy_of_highTail_with_bounded_potential
    (j : Fin 3) {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) :
    ∃ N : ℕ, ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
      ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        (∀ s ∈ J, ∀ E > H, ∃ q : Phase, ¬ PresentWithPotential
          (affineField A (axialStiffnessField j) s) W q E) →
        ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
          W 0 (axialComparisonPhase j) (Iic H) r ∧
          ∀ E, ∃ q : Phase, ¬ PresentWithPotential (affineField A (axialStiffnessField j) s) W q E := by
  obtain ⟨N,_,hpanel⟩ := uniform_measurable_axial_potential_count_and_clearance_on_admissible_compact
    j ha hM hV₀ J (Iic H) hJ hJadm Subset.rfl
  refine ⟨N,fun F hF hcard => ?_⟩
  obtain ⟨r,hr,hradius⟩ := hpanel F hF hcard
  refine ⟨r,hr,fun A hA W hAs hEll hBound hWs hW hhigh => ?_⟩
  obtain ⟨s,hs,hclear⟩ := hradius A hA W hAs hEll hBound hWs hW
  exact ⟨s,hs,hclear,potential_allEnergy_omission_of_highTail_and_clearance hr hclear (hhigh s (hF hs))⟩

/-- The pure-divergence finite-list splice. Each list has its own
uniform positive bounded-window radius. -/
theorem uniform_axial_finitePanel_allEnergy_of_highTail
    (j : Fin 3) {a M H : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (J : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) :
    ∃ N : ℕ, ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
      ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
        (∀ s ∈ J, NoFlatOn (affineField A (axialStiffnessField j) s) (Ioi H)) →
        ∃ s ∈ F, TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
          0 (axialComparisonPhase j) (Iic H) r ∧ NoFlatOn (affineField A (axialStiffnessField j) s) univ := by
  obtain ⟨N,_,hpanel⟩ := uniform_measurable_axial_count_and_clearance_on_admissible_compact
    j ha hM J (Iic H) hJ hJadm Subset.rfl
  refine ⟨N,fun F hF hcard => ?_⟩
  obtain ⟨r,hr,hradius⟩ := hpanel F hF hcard
  refine ⟨r,hr,fun A hA hAs hEll hBound hhigh => ?_⟩
  obtain ⟨s,hs,hclear⟩ := hradius A hA hAs hEll hBound
  refine ⟨s,hs,hclear,fun E _ => ?_⟩
  by_cases hE : E ≤ H
  · rcases hclear E hE with hk | hl
    · exact ⟨0,hk E (by simpa using hr)⟩
    · exact ⟨axialComparisonPhase j,hl E (by simpa using hr)⟩
  · exact hhigh s (hF hs) E (lt_of_not_ge hE)

end PeriodicAcoustic
