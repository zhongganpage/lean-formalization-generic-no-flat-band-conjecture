import PeriodicAcoustic.Class63RowFiniteGain
import PeriodicAcoustic.Class63LiteralSectionLimit

/-! Uniform finite transverse sections preserve the strict return gain
of the preconditioned four-row core at the selected source phase. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class63

open Class47 Class59

private def normalizedRowSectionRangeEquiv (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S) :
    projectionRange (coreMask S) ≃L[ℂ] projectionRange (coreMask S) :=
  (coreSectionEquiv S).symm.trans
    ((finiteRowsWeightEquiv S (coreDetuningForRow r e)).trans (M.trans (coreSectionEquiv S)))

private theorem normalizedRowSectionRangeEquiv_eq (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S)
    (hM : M.toContinuousLinearMap = finiteCenteredCoreForRow S r e) (x : projectionRange (coreMask S)) :
    (normalizedRowSectionRangeEquiv S r e M x : CoreTransverseRows) =
      coreMask S (literalPreconditionedCoreForRow r e (x : CoreTransverseRows)) := by
  let y := (coreSectionEquiv S).symm x
  let z := finiteRowsWeightEquiv S (coreDetuningForRow r e) y
  have hx : finiteRowsInsert S y = x :=
    coreSectionEquiv_apply_coe S y ▸ congrArg Subtype.val ((coreSectionEquiv S).apply_symm_apply x)
  change finiteRowsInsert S (M z) = _
  have hMZ : M z = finiteCenteredCoreForRow S r e z :=
    congrArg (fun A : FiniteCoreRows S →L[ℂ] FiniteCoreRows S => A z) hM
  rw [hMZ,← finiteRowsCompress_literalPreconditionedCoreForRow S r e y,
    finiteRowsCompress_apply,← finiteRowsSection_eq_restrict,finiteRowsInsert_coreMask,hx]

private theorem norm_normalizedRowSectionRangeEquiv_inverse_le
    (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S)
    (hM : M.toContinuousLinearMap = finiteCenteredCoreForRow S r e)
    (δ : ℝ) (hδ : 0 < δ) (hBound : ∀ x, δ*‖x‖ ≤ ‖M x‖) :
    ‖(normalizedRowSectionRangeEquiv S r e M).symm.toContinuousLinearMap‖ ≤
      1+(1+‖literalCenteredMaterial‖)/δ := by
  let J := finiteRowsWeightEquiv (ι := Fin 4) S (coreDetuningForRow r e)
  let N := J.symm.toContinuousLinearMap.comp M.symm.toContinuousLinearMap
  have hN : ‖N‖ ≤ 1+(1+‖literalCenteredMaterial‖)/δ := by
    apply norm_preconditionedSection_inverse_le M J (finiteCoreKineticForRow S r e)
      (finiteRowsCompress S literalCenteredMaterial) δ ‖literalCenteredMaterial‖ hδ hM
    · exact finiteRowsCompress_norm_le S literalCenteredMaterial
    · exact hBound
    · exact norm_finiteRowsWeightEquiv_symm_le S (coreDetuningForRow r e)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖coreSectionEquiv S (N ((coreSectionEquiv S).symm x))‖ ≤ _
  rw [coreSectionEquiv_norm,← coreSectionEquiv_symm_norm S x]
  exact (N.le_opNorm _).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))

private theorem exists_paddedRowSection_equiv (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S)
    (hM : M.toContinuousLinearMap = finiteCenteredCoreForRow S r e)
    (δ : ℝ) (hδ : 0 < δ) (hBound : ∀ x, δ*‖x‖ ≤ ‖M x‖) :
    let hP := fun u => congrArg (fun P : CoreTransverseRows →L[ℂ] CoreTransverseRows => P u)
      (coreMask_idempotent S)
    ∃ T : CoreTransverseRows ≃L[ℂ] CoreTransverseRows,
      T.toContinuousLinearMap = paddedSection (coreMask S) (literalPreconditionedCoreForRow r e) ∧
      T.symm.toContinuousLinearMap = paddedRangeInverse (coreMask S) hP (normalizedRowSectionRangeEquiv S r e M) ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ (1+(1+‖literalCenteredMaterial‖)/δ)+2 := by
  intro hP
  exact exists_paddedSection_equiv_of_range_equiv (coreMask S) (literalPreconditionedCoreForRow r e) hP
    (normalizedRowSectionRangeEquiv S r e M) _ (coreMask_norm_le S)
    (norm_normalizedRowSectionRangeEquiv_inverse_le S r e M hM δ hδ hBound)
    (normalizedRowSectionRangeEquiv_eq S r e M hM)

private theorem paddedRowSection_inverse_on_projected (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S) (hP : ∀ u, coreMask S (coreMask S u) = coreMask S u)
    (T : CoreTransverseRows ≃L[ℂ] CoreTransverseRows)
    (hT : T.symm.toContinuousLinearMap =
      paddedRangeInverse (coreMask S) hP (normalizedRowSectionRangeEquiv S r e M))
    (u : CoreTransverseRows) :
    T.symm (coreMask S u) = finiteRowsInsert S
      ((finiteRowsWeightEquiv S (coreDetuningForRow r e)).symm (M.symm (finiteRowsSection S u))) := by
  have hOnto : projectionOntoRange (coreMask S) hP (coreMask S u) =
      coreSectionEquiv S (finiteRowsSection S u) := by
    apply Subtype.ext
    change coreMask S (coreMask S u) = finiteRowsInsert S (finiteRowsSection S u)
    rw [hP,finiteRowsInsert_coreMask]
  change T.symm.toContinuousLinearMap (coreMask S u) = _
  rw [hT,paddedRangeInverse_apply,hP,sub_self,add_zero,hOnto]
  change (coreSectionEquiv S
    ((finiteRowsWeightEquiv S (coreDetuningForRow r e)).symm
      (M.symm ((coreSectionEquiv S).symm (coreSectionEquiv S (finiteRowsSection S u))))) : CoreTransverseRows) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,coreSectionEquiv_apply_coe]

private theorem paddedRowSection_returnGain (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S) (hP : ∀ u, coreMask S (coreMask S u) = coreMask S u)
    (T : CoreTransverseRows ≃L[ℂ] CoreTransverseRows)
    (hT : T.symm.toContinuousLinearMap =
      paddedRangeInverse (coreMask S) hP (normalizedRowSectionRangeEquiv S r e M)) :
    (literalPreconditionedRightForRow r e).comp
        (T.symm.toContinuousLinearMap.comp ((coreMask S).comp literalLeftOperator)) =
      (literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S)) := by
  apply ContinuousLinearMap.ext
  intro f
  change literalRightOperator (coreWeightInverseForRow r e (T.symm (coreMask S (literalLeftOperator f)))) =
    literalRightOperator (finiteRowsInsert S (M.symm (finiteRowsSection S (literalLeftOperator f))))
  rw [paddedRowSection_inverse_on_projected S r e M hP T hT,
    coreWeightInverseForRow_finiteRowsInsert,ContinuousLinearEquiv.apply_symm_apply]

theorem exists_literalPreconditionedCoreForRow_equiv_of_finiteSections
    (r : WindowRow) (e : ℝ) (seed : Finset TransverseIndex) (δ g : ℝ) (hδ : 0 < δ) (hg : 0 ≤ g)
    (hSections : ∀ S : Finset TransverseIndex, seed ⊆ S →
      ∃ M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S,
        M.toContinuousLinearMap = finiteCenteredCoreForRow S r e ∧
        (∀ x, δ*‖x‖ ≤ ‖M x‖) ∧
        ‖(literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S))‖ ≤ g) :
    ∃ M : CoreTransverseRows ≃L[ℂ] CoreTransverseRows,
      M.toContinuousLinearMap = literalPreconditionedCoreForRow r e ∧
      ‖(literalPreconditionedRightForRow r e).comp (M.symm.toContinuousLinearMap.comp literalLeftOperator)‖ ≤ g := by
  let enlarge (S : Finset TransverseIndex) := seed ∪ S
  let P (S : Finset TransverseIndex) := coreMask (enlarge S)
  let A := literalPreconditionedCoreForRow r e
  let K := (1+(1+‖literalCenteredMaterial‖)/δ)+2
  have hK : 0 < K := by dsimp [K]; positivity
  have hEnlarge : Tendsto enlarge atTop atTop := by
    apply tendsto_atTop.2
    intro S
    apply (eventually_ge_atTop S).mono
    intro T hST
    exact hST.trans Finset.subset_union_right
  have hStrong (u : CoreTransverseRows) : Tendsto (fun S => P S u) atTop (𝓝 u) :=
    (tendsto_coreMask u).comp hEnlarge
  choose M hM hBound hGain using fun S : Finset TransverseIndex =>
    hSections (enlarge S) Finset.subset_union_left
  choose T hT hTinv hInv using fun S : Finset TransverseIndex =>
    exists_paddedRowSection_equiv (enlarge S) r e (M S) (hM S) δ hδ (hBound S)
  have hNorm (S : Finset TransverseIndex) : ‖P S‖ ≤ 1 := coreMask_norm_le _
  have hSelf (S : Finset TransverseIndex) : (P S).adjoint = P S := coreMask_selfAdjoint _
  have hBij : Function.Bijective A :=
    bijective_of_paddedSection_inverses atTop P A T K hK hNorm hSelf hStrong hT hInv
  let F := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hBij.injective)
    (LinearMap.range_eq_top.mpr hBij.surjective)
  refine ⟨F,rfl,?_⟩
  apply norm_returnGain_le_of_projected_sections atTop F T P literalLeftOperator
    (literalPreconditionedRightForRow r e) K g hg hStrong
  · intro u
    have h := tendsto_paddedSection atTop P A hNorm hStrong u
    have hEq : (fun S => T S u) = fun S => paddedSection (P S) A u := by
      funext S
      change (T S).toContinuousLinearMap u = _
      rw [hT S]
    rw [hEq]
    exact h
  · exact hInv
  · intro S
    change ‖(literalPreconditionedRightForRow r e).comp
      ((T S).symm.toContinuousLinearMap.comp ((coreMask (enlarge S)).comp literalLeftOperator))‖ ≤ g
    rw [paddedRowSection_returnGain (enlarge S) r e (M S) _ (T S) (hTinv S)]
    exact hGain S

end PeriodicAcoustic.Class63
