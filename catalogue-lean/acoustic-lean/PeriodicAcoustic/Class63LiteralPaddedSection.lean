import PeriodicAcoustic.Class63CoreSectionRange
import PeriodicAcoustic.Class63FiniteSectionEquiv

/-! Uniform bounds for the finite centered inverse become uniform
bounds for the actual padded Fourier sections. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class47 Class59

def normalizedSectionRangeEquiv (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S) :
    projectionRange (coreMask S) ≃L[ℂ] projectionRange (coreMask S) :=
  (coreSectionEquiv S).symm.trans
    ((finiteRowsWeightEquiv S (coreKineticParameter i e)).trans (M.trans (coreSectionEquiv S)))

theorem normalizedSectionRangeEquiv_eq (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S)
    (hM : M.toContinuousLinearMap = finiteCenteredCore S i e)
    (x : projectionRange (coreMask S)) :
    (normalizedSectionRangeEquiv S i e M x : CoreTransverseRows) =
      coreMask S (literalPreconditionedCore i e (x : CoreTransverseRows)) := by
  let y := (coreSectionEquiv S).symm x
  let z := finiteRowsWeightEquiv S (coreKineticParameter i e) y
  have hx : finiteRowsInsert S y = x :=
    coreSectionEquiv_apply_coe S y ▸ congrArg Subtype.val ((coreSectionEquiv S).apply_symm_apply x)
  change finiteRowsInsert S (M z) = _
  have hMZ : M z = finiteCenteredCore S i e z :=
    congrArg (fun A : FiniteCoreRows S →L[ℂ] FiniteCoreRows S => A z) hM
  rw [hMZ,← finiteRowsCompress_literalPreconditionedCore S i e y,
    finiteRowsCompress_apply,← finiteRowsSection_eq_restrict,finiteRowsInsert_coreMask,hx]

theorem norm_normalizedSectionRangeEquiv_inverse_le (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S)
    (hM : M.toContinuousLinearMap = finiteCenteredCore S i e)
    (δ : ℝ) (hδ : 0 < δ) (hBound : ∀ x, δ*‖x‖ ≤ ‖M x‖) :
    ‖(normalizedSectionRangeEquiv S i e M).symm.toContinuousLinearMap‖ ≤
      1+(1+‖literalCenteredMaterial‖)/δ := by
  let J := finiteRowsWeightEquiv (ι := Fin 4) S (coreKineticParameter i e)
  let N := J.symm.toContinuousLinearMap.comp M.symm.toContinuousLinearMap
  have hN : ‖N‖ ≤ 1+(1+‖literalCenteredMaterial‖)/δ := by
    apply norm_preconditionedSection_inverse_le M J (finiteCoreKinetic S i e)
      (finiteRowsCompress S literalCenteredMaterial) δ ‖literalCenteredMaterial‖ hδ hM
    · exact finiteRowsCompress_norm_le S literalCenteredMaterial
    · exact hBound
    · exact norm_finiteRowsWeightEquiv_symm_le S (coreKineticParameter i e)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖coreSectionEquiv S (N ((coreSectionEquiv S).symm x))‖ ≤ _
  rw [coreSectionEquiv_norm,← coreSectionEquiv_symm_norm S x]
  exact (N.le_opNorm _).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))

theorem exists_paddedLiteralSection_equiv (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S)
    (hM : M.toContinuousLinearMap = finiteCenteredCore S i e)
    (δ : ℝ) (hδ : 0 < δ) (hBound : ∀ x, δ*‖x‖ ≤ ‖M x‖) :
    let hP := fun u => congrArg (fun P : CoreTransverseRows →L[ℂ] CoreTransverseRows => P u)
      (coreMask_idempotent S)
    ∃ T : CoreTransverseRows ≃L[ℂ] CoreTransverseRows,
      T.toContinuousLinearMap = paddedSection (coreMask S) (literalPreconditionedCore i e) ∧
      T.symm.toContinuousLinearMap = paddedRangeInverse (coreMask S) hP (normalizedSectionRangeEquiv S i e M) ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ (1+(1+‖literalCenteredMaterial‖)/δ)+2 := by
  intro hP
  exact exists_paddedSection_equiv_of_range_equiv (coreMask S) (literalPreconditionedCore i e) hP
    (normalizedSectionRangeEquiv S i e M) _ (coreMask_norm_le S)
    (norm_normalizedSectionRangeEquiv_inverse_le S i e M hM δ hδ hBound)
    (normalizedSectionRangeEquiv_eq S i e M hM)

end PeriodicAcoustic.Class63
