import PeriodicAcoustic.Class56ShellContacts
import PeriodicAcoustic.Class56RetainedPencil

/-! The exact high-energy criterion, with phase selection already
discharged at the literal Class 56 cutoff. -/

noncomputable section

open Set MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class56

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

section ReferenceCriterion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

set_option maxHeartbeats 1000000 in
/-- Once the retained weak reference is injective, its inverse, row
bounds, and shell cancellation omit the actual physical energy. -/
theorem not_flat_of_retained_row_bounds (e : ℝ) (β : TransversePhase)
    (P : CellL2 →L[ℂ] F) (J : F →L[ℂ] CellL2) (K χ : F →L[ℂ] F)
    (hi : Function.Injective (retainedPencil e β (J.comp (K.comp P))))
    (hχ : ‖χ‖ ≤ 1) (hK : ‖K‖ ≤ 12/5) (hzero : χ*K*χ = 0)
    (hC : let D := retainedPencilEquiv e β (J.comp (K.comp P)) hi
      let C := P.comp ((valueSpaceReferenceInverse D (formGraphValue 0)).comp J)
      ‖C‖ ≤ 5 ∧ ‖(1-χ)*C‖ ≤ 301/shellHalfWidth ∧ ‖C*(1-χ)‖ ≤ 301/shellHalfWidth) :
    ¬ Flat Class49.tensor.field (physicalScale*e) := by
  let D := retainedPencilEquiv e β (J.comp (K.comp P)) hi
  have hD : normalizedPencil e β = D.toContinuousLinearMap +
      (formGraphValue 0).adjoint.comp (J.comp (K.comp (P.comp (formGraphValue 0)))) := by
    rw [retainedPencilEquiv_toContinuousLinearMap]
    let V := formGraphValue 0
    let W := V.adjoint.comp (J.comp (K.comp (P.comp V)))
    change normalizedPencil e β = (normalizedPencil e β-W)+W
    exact (sub_add_cancel _ _).symm
  exact not_flat_of_explicit_row_comparison e β D P J K χ hD hχ hK hzero hC

/-- The fixed physical cutoff follows from the retained inverse bounds
at the phases selected by the five-shift contact geometry. -/
theorem noFlatOn_explicitCutoff_of_retained_row_comparisons
    (h : ∀ e : ℝ, normalizedCutoff ≤ e → ∀ β ∈ transversePhaseBox 1,
      (∀ q ∈ contactShifts, ∀ m : TransverseIndex,
        m ∈ freeTransverseShell 1 1 e shellHalfWidth β →
          m+q ∉ freeTransverseShell 1 1 e shellHalfWidth β) →
      ∃ (P : CellL2 →L[ℂ] F) (J : F →L[ℂ] CellL2) (K χ : F →L[ℂ] F)
        (hi : Function.Injective (retainedPencil e β (J.comp (K.comp P)))),
        ‖χ‖ ≤ 1 ∧ ‖K‖ ≤ 12/5 ∧ χ*K*χ = 0 ∧
        let D := retainedPencilEquiv e β (J.comp (K.comp P)) hi
        let C := P.comp ((valueSpaceReferenceInverse D (formGraphValue 0)).comp J)
        ‖C‖ ≤ 5 ∧ ‖(1-χ)*C‖ ≤ 301/shellHalfWidth ∧ ‖C*(1-χ)‖ ≤ 301/shellHalfWidth) :
    NoFlatOn Class49.tensor.field (Ici physicalCutoff) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  change physicalCutoff ≤ E at hE
  let e := E/physicalScale
  have he : normalizedCutoff ≤ e := (physicalCutoff_le_iff E).mp hE
  obtain ⟨β,hβ,hContacts⟩ := exists_transversePhase_without_contacts he
  obtain ⟨P,J,K,χ,hi,hχ,hK,hshell,hC⟩ := h e he β hβ hContacts
  have hscale : physicalScale*e = E := by
    dsimp only [e]
    simpa only [mul_comm] using div_mul_cancel₀ E physicalScale_pos.ne'
  rw [← hscale]
  exact not_flat_of_retained_row_bounds e β P J K χ hi hχ hK hshell hC

end ReferenceCriterion
end PeriodicAcoustic.Class56
