import PeriodicAcoustic.PanelResolventGap

/-! A compact energy window needs only finitely many phases from an
arbitrary collection of comparison phases. -/

noncomputable section

open Set

namespace PeriodicAcoustic

/-- Testing invertibility throughout a compact energy window reduces to
a finite set of entries, with no countability hypothesis on the initial
collection. -/
theorem finite_subpanel_of_compact_separation {ι X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (F : ι → X → H →L[ℂ] H) (hF : ∀ j, Continuous (F j)) {W : Set X} (hW : IsCompact W)
    (hsep : ∀ E ∈ W, ∃ j, IsUnit (F j E)) :
    ∃ J : Finset ι, ∀ E ∈ W, ∃ j ∈ J, IsUnit (F j E) := by
  let U (j : ι) : Set X := {E | IsUnit (F j E)}
  have hu (j : ι) : IsOpen (U j) := (Units.isOpen (R := H →L[ℂ] H)).preimage (hF j)
  have hc : W ⊆ ⋃ j, U j := fun e he => mem_iUnion.mpr (hsep e he)
  obtain ⟨J,hJ⟩ := hW.elim_finite_subcover U hu hc
  refine ⟨J,fun E hE => ?_⟩
  obtain ⟨j,hj,hu'⟩ := mem_iUnion₂.mp (hJ hE)
  exact ⟨j,hj,show IsUnit (F j E) from hu'⟩

end PeriodicAcoustic
