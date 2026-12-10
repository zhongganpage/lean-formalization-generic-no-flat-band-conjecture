import PeriodicAcoustic.Class62PreliminaryAmbientPhysicalLiteral
import PeriodicAcoustic.Class62VerifiedEndpoint
import PeriodicAcoustic.ComplexPencilInvertibility

/-! Bounded invertibility at the complex phase selected by each Class 62
horizontal detuning comparison. -/

noncomputable section

namespace PeriodicAcoustic.Class62

open Class59 Class65

private theorem isUnit_complexFormPencil_of_normalizedPencil_injective (e β : ℝ)
    (h : Function.Injective (normalizedPencil e (zeroVerticalPhase β))) :
    IsUnit (complexFormPencil Class49.tensor.field Class49.tensor.boundedField
      (Class56.physicalScale*e) (normalizedPhase (zeroVerticalPhase β))) := by
  apply (isUnit_complexFormPencil_iff_omitted _ _ (by norm_num) Class49.elliptic _ _).mpr
  rintro ⟨u, hu, hZero⟩
  apply hu
  apply h
  simp only [normalizedPencil, smul_apply, hZero, smul_zero, map_zero]

theorem isUnit_complexFormPencil_of_preliminary_detuning {e β : ℝ}
    (hβ : HorizontalSquaresAvoid e 368 12 β) :
    IsUnit (complexFormPencil Class49.tensor.field Class49.tensor.boundedField
      (Class56.physicalScale*e) (normalizedPhase (zeroVerticalPhase β))) := by
  apply isUnit_complexFormPencil_of_normalizedPencil_injective
  exact normalizedPencil_injective_of_physical_strictComparison e (zeroVerticalPhase β)
    (997555/1000000) (by norm_num)
    (preliminary_physical_comparison_of_checked hβ checkPreliminaryStoredWitness_literal)

theorem isUnit_complexFormPencil_of_sharpened_detuning {e β : ℝ}
    (hβ : HorizontalSquaresAvoid e 293 12 β) :
    IsUnit (complexFormPencil Class49.tensor.field Class49.tensor.boundedField
      (Class56.physicalScale*e) (normalizedPhase (zeroVerticalPhase β))) := by
  apply isUnit_complexFormPencil_of_normalizedPencil_injective
  apply normalizedPencil_injective_of_physical_strictComparison e (zeroVerticalPhase β)
    (989344/1000000) (by norm_num)
  exact sharpened_physical_comparison_of_rows hβ (fun p => (sharpenedGlobalWitness p : ℝ))
    (fun p => by exact_mod_cast sharpenedGlobalWitness_pos p)
    (sharpenedGlobalWitness_row_certificate sharpenedInteriorRowsChecked_literal)

#print axioms isUnit_complexFormPencil_of_preliminary_detuning
#print axioms isUnit_complexFormPencil_of_sharpened_detuning

end PeriodicAcoustic.Class62
