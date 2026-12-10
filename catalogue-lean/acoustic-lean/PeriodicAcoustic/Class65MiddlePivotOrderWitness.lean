import PeriodicAcoustic.Class65MiddleAnnulusComparison

/-! A supplied list of distinctly labeled lift rows determines a valid
pivot order once its size and membership in the exact core are checked. -/

namespace PeriodicAcoustic.Class65

open Class63 Class59 MiddleWindowRow

def annulusPivotLabelAt (F : Finset TransverseIndex) (labels : List (LiftRow × TransverseIndex))
    (hInside : ∀ p ∈ labels, p.2 ∈ F) (j : Fin labels.length) : AnnulusCoreIndex F :=
  let p := labels.get j
  (p.1,⟨p.2,hInside p (List.get_mem _ _)⟩)

theorem annulusPivotLabelAt_injective (F : Finset TransverseIndex)
    (labels : List (LiftRow × TransverseIndex)) (hInside : ∀ p ∈ labels, p.2 ∈ F)
    (hDistinct : labels.Nodup) : Function.Injective (annulusPivotLabelAt F labels hInside) := by
  intro i j h
  apply hDistinct.injective_get
  exact congrArg (fun k : AnnulusCoreIndex F => (k.1,k.2.val)) h

noncomputable def annulusPivotEquivOfList (F : Finset TransverseIndex)
    (labels : List (LiftRow × TransverseIndex)) (hInside : ∀ p ∈ labels, p.2 ∈ F)
    (hDistinct : labels.Nodup) (hLength : labels.length = 8*F.card) :
    Fin labels.length ≃ AnnulusCoreIndex F := by
  let A := annulusPivotLabelAt F labels hInside
  have hA : Function.Injective A := annulusPivotLabelAt_injective F labels hInside hDistinct
  have hCard : Fintype.card (Fin labels.length) = Fintype.card (AnnulusCoreIndex F) := by
    simpa [AnnulusCoreIndex,LiftRow] using hLength
  let E := Fintype.equivOfCardEq hCard
  have hAux : Function.Injective (A ∘ E.symm) := hA.comp E.symm.injective
  have hSurj := Finite.injective_iff_surjective.mp hAux
  refine Equiv.ofBijective A ⟨hA,fun y => ?_⟩
  obtain ⟨x,hx⟩ := hSurj y
  exact ⟨E.symm x,hx⟩

end PeriodicAcoustic.Class65
