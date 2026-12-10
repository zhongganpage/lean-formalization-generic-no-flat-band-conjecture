import PeriodicAcoustic.Class63LiteralPaddedSection

/-! The finite gain uses the original boundary spaces. Only the
centered solve is compressed to finitely many transverse modes. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class47 Class59

def literalFiniteLeft (S : Finset TransverseIndex) : CoreTransverseRows →L[ℂ] FiniteCoreRows S :=
  (finiteRowsSection S).comp literalLeftOperator

def literalFiniteRight (S : Finset TransverseIndex) : FiniteCoreRows S →L[ℂ] CoreTransverseRows :=
  literalRightOperator.comp (finiteRowsInsertIsometry S).toContinuousLinearMap

theorem norm_literalFiniteLeft_le (S : Finset TransverseIndex) :
    ‖literalFiniteLeft S‖ ≤ ‖literalLeftOperator‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg literalLeftOperator)
  intro x
  let Q := finiteRowsSection (ι := Fin 4) S
  let y := literalLeftOperator x
  change ‖Q y‖ ≤ ‖literalLeftOperator‖ * ‖x‖
  calc
    _ ≤ ‖Q‖*‖y‖ := Q.le_opNorm y
    _ ≤ ‖y‖ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (finiteRowsSection_norm_le (ι := Fin 4) S) (norm_nonneg y)
    _ ≤ _ := literalLeftOperator.le_opNorm x

theorem norm_literalFiniteRight_le (S : Finset TransverseIndex) :
    ‖literalFiniteRight S‖ ≤ ‖literalRightOperator‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖literalRightOperator (finiteRowsInsert S x)‖ ≤ ‖literalRightOperator‖*‖x‖
  rw [← norm_finiteRowsInsert S x]
  exact literalRightOperator.le_opNorm _

theorem paddedLiteralSection_inverse_on_projected (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S)
    (hP : ∀ u, coreMask S (coreMask S u) = coreMask S u)
    (T : CoreTransverseRows ≃L[ℂ] CoreTransverseRows)
    (hT : T.symm.toContinuousLinearMap =
      paddedRangeInverse (coreMask S) hP (normalizedSectionRangeEquiv S i e M))
    (u : CoreTransverseRows) :
    T.symm (coreMask S u) = finiteRowsInsert S
      ((finiteRowsWeightEquiv S (coreKineticParameter i e)).symm (M.symm (finiteRowsSection S u))) := by
  have hOnto : projectionOntoRange (coreMask S) hP (coreMask S u) =
      coreSectionEquiv S (finiteRowsSection S u) := by
    apply Subtype.ext
    change coreMask S (coreMask S u) = finiteRowsInsert S (finiteRowsSection S u)
    rw [hP,finiteRowsInsert_coreMask]
  change T.symm.toContinuousLinearMap (coreMask S u) = _
  rw [hT,paddedRangeInverse_apply,hP,sub_self,add_zero,hOnto]
  change (coreSectionEquiv S
    ((finiteRowsWeightEquiv S (coreKineticParameter i e)).symm
      (M.symm ((coreSectionEquiv S).symm (coreSectionEquiv S (finiteRowsSection S u))))) : CoreTransverseRows) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,coreSectionEquiv_apply_coe]

theorem paddedLiteralSection_returnGain (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S)
    (hP : ∀ u, coreMask S (coreMask S u) = coreMask S u)
    (T : CoreTransverseRows ≃L[ℂ] CoreTransverseRows)
    (hT : T.symm.toContinuousLinearMap =
      paddedRangeInverse (coreMask S) hP (normalizedSectionRangeEquiv S i e M)) :
    (literalPreconditionedRight i e).comp
        (T.symm.toContinuousLinearMap.comp ((coreMask S).comp literalLeftOperator)) =
      (literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S)) := by
  apply ContinuousLinearMap.ext
  intro f
  change literalRightOperator (coreWeightInverse i e (T.symm (coreMask S (literalLeftOperator f)))) =
    literalRightOperator (finiteRowsInsert S (M.symm (finiteRowsSection S (literalLeftOperator f))))
  rw [paddedLiteralSection_inverse_on_projected S i e M hP T hT,
    coreWeightInverse_finiteRowsInsert,ContinuousLinearEquiv.apply_symm_apply]

end PeriodicAcoustic.Class63
