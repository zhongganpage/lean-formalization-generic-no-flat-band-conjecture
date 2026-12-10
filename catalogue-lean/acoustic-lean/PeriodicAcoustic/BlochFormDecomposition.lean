import PeriodicAcoustic.WholeSpaceOmission

/-! Closed form-domain transport under the componentwise Bloch unitary. -/

noncomputable section

open MeasureTheory Set

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The componentwise Bloch transform, regarded as an equivalence of the
ambient coordinate spaces. -/
def blochFormDataEquiv : WholeSpaceFormData ≃L[ℂ] PeriodicBlochFormData :=
  ContinuousLinearEquiv.piCongrRight fun _ => periodicWholeSpaceBlochEquiv.toContinuousLinearEquiv

@[simp] theorem blochFormDataEquiv_apply (F : WholeSpaceFormData) : blochFormDataEquiv F = blochFormData F := rfl

@[simp] theorem blochFormDataEquiv_symm_apply (G : PeriodicBlochFormData) (i : BlochFormIndex) :
    blochFormDataEquiv.symm G i = periodicWholeSpaceBlochEquiv.symm (G i) := rfl

/-- The transformed closed Euclidean form domain is the set of L² tuples
that satisfy the physical shifted graph constraint at almost every phase. -/
theorem mem_wholeSpaceClosedForm_iff_blochGraph (htests : BlochIndicatorTestsInCore) (F : WholeSpaceFormData) :
    F ∈ wholeSpaceClosedForm ↔ ∀ᵐ q : Cell ∂volume, ∃ w : formGraph (blochPhaseLift q),
      ∀ i, blochFormData F i q = w.1 i := by
  constructor
  · intro hF
    filter_upwards [blochFormData_ae_fibreGraph F hF] with q hq
    obtain ⟨w, hv, hd⟩ := hq
    exact ⟨w, fun i => i.casesOn hv hd⟩
  · intro hF
    let K := wholeSpaceFormSubmodule.map blochFormDataEquiv.toLinearEquiv.toLinearMap
    have hK : IsClosed (K : Set PhaseGraphData) :=
      blochFormDataEquiv.toHomeomorph.isClosedMap _ (Submodule.isClosed_topologicalClosure _)
    have hmode (s : Set Cell) (hs : MeasurableSet s) (n : Index) :
        phaseGraphSectionMap (graphIndicator 0 hs (phaseGraphMode 0 n)) ∈ K := by
      obtain ⟨G, hG, hBG⟩ := htests s hs n
      exact ⟨G, hG, hBG⟩
    obtain ⟨G, hG, hBG⟩ := mem_closed_of_phaseGraphIndicators K hK hmode (blochFormData F) hF
    exact blochFormDataEquiv.injective hBG ▸ hG

/-- The value in a whole-space form tuple uniquely determines the
derivatives. This follows from the injectivity of each fibre graph value. -/
theorem wholeSpaceForm_zero_of_value_zero (F : WholeSpaceFormData) (hF : F ∈ wholeSpaceClosedForm)
    (hval : F none = 0) : F = 0 := by
  have hval' : ∀ᵐ q : Cell ∂volume, blochFormData F none q = 0 := by
    change ∀ᵐ q : Cell ∂volume, periodicWholeSpaceBlochEquiv (F none) q = 0
    rw [hval, map_zero]
    exact Lp.coeFn_zero CellL2 2 (volume : Measure Cell)
  have h (i : BlochFormIndex) : ∀ᵐ q : Cell ∂volume, blochFormData F i q = 0 := by
    filter_upwards [blochFormData_ae_fibreGraph F hF, hval'] with q hq hz
    obtain ⟨w, hw, hg⟩ := hq
    have hzero := formGraph_zero_of_value_zero _ w (hw.symm.trans hz)
    cases i with
    | none => exact hz
    | some j => simpa only [hzero, map_zero] using hg j
  funext i
  apply periodicWholeSpaceBlochEquiv.injective
  change periodicWholeSpaceBlochEquiv (F i) = periodicWholeSpaceBlochEquiv 0
  rw [map_zero]
  apply Lp.ext
  filter_upwards [h i, Lp.coeFn_zero CellL2 2 (volume : Measure Cell)] with q hq hz
  exact hq.trans hz.symm

end PeriodicAcoustic
