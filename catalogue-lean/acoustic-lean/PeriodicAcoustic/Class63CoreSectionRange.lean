import PeriodicAcoustic.Class63FiniteCoreNormalization
import PeriodicAcoustic.Class63PaddedRangeInverse

/-! Identify Euclidean four-row Fourier sections with the same closed
range used by the padded bounded normalization. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class47 Class59

theorem finiteRowsInsert_coreMask (S : Finset TransverseIndex) (u : CoreTransverseRows) :
    finiteRowsInsert S (finiteRowsSection S u) = coreMask S u := by
  rw [finiteRowsSection_eq_restrict]
  apply PiLp.ext
  intro i
  apply lp.ext
  funext m
  rw [finiteRowsInsert_restrict,coreMask_apply]

theorem coreMask_finiteRowsInsert (S : Finset TransverseIndex) (x : FiniteCoreRows S) :
    coreMask S (finiteRowsInsert S x) = finiteRowsInsert S x := by
  rw [← finiteRowsInsert_coreMask,finiteRowsSection_eq_restrict,finiteRowsRestrict_insert]

def coreSectionEmbedding (S : Finset TransverseIndex) :
    FiniteCoreRows S →L[ℂ] projectionRange (coreMask S) :=
  (finiteRowsInsertIsometry S).toContinuousLinearMap.codRestrict _ (fun x =>
    (mem_projectionRange_iff _ _).mpr (coreMask_finiteRowsInsert S x))

def coreSectionRestriction (S : Finset TransverseIndex) :
    projectionRange (coreMask S) →L[ℂ] FiniteCoreRows S :=
  (finiteRowsSection S).comp (projectionRange (coreMask S)).subtypeL

theorem coreSectionRestriction_embedding (S : Finset TransverseIndex) (x : FiniteCoreRows S) :
    coreSectionRestriction S (coreSectionEmbedding S x) = x := by
  change finiteRowsSection S (finiteRowsInsert S x) = x
  rw [finiteRowsSection_eq_restrict,finiteRowsRestrict_insert]

theorem coreSectionEmbedding_restriction (S : Finset TransverseIndex)
    (x : projectionRange (coreMask S)) :
    coreSectionEmbedding S (coreSectionRestriction S x) = x := by
  apply Subtype.ext
  change finiteRowsInsert S (finiteRowsSection S (x : CoreTransverseRows)) = x
  rw [finiteRowsInsert_coreMask]
  exact (mem_projectionRange_iff _ _).mp x.property

def coreSectionEquiv (S : Finset TransverseIndex) :
    FiniteCoreRows S ≃L[ℂ] projectionRange (coreMask S) where
  toLinearEquiv :=
    { (coreSectionEmbedding S).toLinearMap with
      invFun := coreSectionRestriction S
      left_inv := coreSectionRestriction_embedding S
      right_inv := coreSectionEmbedding_restriction S }
  continuous_toFun := (coreSectionEmbedding S).continuous
  continuous_invFun := (coreSectionRestriction S).continuous

theorem coreSectionEquiv_apply_coe (S : Finset TransverseIndex) (x : FiniteCoreRows S) :
    (coreSectionEquiv S x : CoreTransverseRows) = finiteRowsInsert S x := rfl

theorem coreSectionEquiv_symm_apply (S : Finset TransverseIndex)
    (x : projectionRange (coreMask S)) :
    (coreSectionEquiv S).symm x = finiteRowsSection S (x : CoreTransverseRows) := rfl

theorem coreSectionEquiv_norm (S : Finset TransverseIndex) (x : FiniteCoreRows S) :
    ‖coreSectionEquiv S x‖ = ‖x‖ :=
  norm_finiteRowsInsert S x

theorem coreSectionEquiv_symm_norm (S : Finset TransverseIndex)
    (x : projectionRange (coreMask S)) :
    ‖(coreSectionEquiv S).symm x‖ = ‖x‖ := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (coreSectionEquiv_norm S ((coreSectionEquiv S).symm x)).symm

end PeriodicAcoustic.Class63
