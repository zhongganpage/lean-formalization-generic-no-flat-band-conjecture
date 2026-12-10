import PeriodicAcoustic.Class63WeightedBoundaryTrace

/-! The signs and weights in the literal physical Class 63 disk reduction. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class38 Class56

attribute [local instance] circleHaarMeasureSpace

private def negativeBoundaryRows : Finset ℤ := {-4,-3}

/-- The source signs on the four physical boundary rows, extended by
the identity on their orthogonal complement in the value space. -/
def tailBoundarySign : CellL2 →L[ℂ] CellL2 :=
  1-((2:ℝ):ℂ) • finiteAxialTrace negativeBoundaryRows

private theorem tailBoundarySign_coeff (f : CellL2) (n : Index) :
    mFourierCoeff (tailBoundarySign f) n =
      if n 0 ∈ negativeBoundaryRows then -mFourierCoeff f n else mFourierCoeff f n := by
  rw [tailBoundarySign,sub_apply,one_apply_eq_self,smul_apply,← coefficientCLM_apply n,
    map_sub,map_smul,smul_eq_mul]
  by_cases hn : n 0 ∈ negativeBoundaryRows
  · norm_num [coefficientCLM_apply,finiteAxialTrace_coeff,hn]
    ring
  · simp [coefficientCLM_apply,finiteAxialTrace_coeff,hn]

theorem tailBoundarySign_isSelfAdjoint : IsSelfAdjoint tailBoundarySign := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (tailBoundarySign f) g = inner ℂ f (tailBoundarySign g)
  simp only [tailBoundarySign,sub_apply,one_apply_eq_self,smul_apply,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  rw [← ContinuousLinearMap.adjoint_inner_right,finiteAxialTrace_adjoint]

theorem tailBoundarySign_involutive : Function.Involutive tailBoundarySign := by
  intro f
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  by_cases hn : n 0 ∈ negativeBoundaryRows <;> simp [mFourierBasis_repr,tailBoundarySign_coeff,hn]

theorem tailBoundarySign_norm (f : CellL2) : ‖tailBoundarySign f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp tailBoundarySign_isSelfAdjoint)
    f (tailBoundarySign f)
  change inner ℂ (tailBoundarySign f) (tailBoundarySign f) = inner ℂ f (tailBoundarySign (tailBoundarySign f)) at hs
  rw [hs,tailBoundarySign_involutive]

theorem graphTailTrace_intertwines_sign (u : formGraph 0) :
    graphTailTrace (sourceReferenceSign u) = tailBoundarySign (graphTailTrace u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,tailBoundarySign_coeff]
  by_cases hn : n 0 ∈ tailBoundaryAxialRows
  · have hs : n 0 ∈ negativeBoundaryRows ↔ n 0 < 0 := by
      rw [mem_tailBoundaryAxialRows] at hn
      simp only [negativeBoundaryRows,Finset.mem_insert,Finset.mem_singleton]
      omega
    simp only [graphTailTrace,ContinuousLinearMap.comp_apply,tailTraceSqrt,
      weightedAxialTrace_coeff,hn,ite_true,sourceReferenceSign_coeff,hs]
    split_ifs <;> simp
  · simp [graphTailTrace,ContinuousLinearMap.comp_apply,tailTraceSqrt,weightedAxialTrace_coeff,hn]

def literalCenteredCoreReference (e : ℝ) (β : Fin 2 → ℝ) : GraphMap :=
  centeredCoreReference e β normalizedLeftBoundary normalizedRightBoundary tailBoundarySign

/-- The literal physical kernel is excluded across the source's middle
window by the exterior signed trace and the centered-core strict gain. -/
theorem noFlatOn_middle_of_literalTrace_and_gain
    (A M : Fin 7 → ℝ → formGraph 0 ≃L[ℂ] formGraph 0)
    (hA : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      (A i e).toContinuousLinearMap = exteriorGraphReference (normalizedPencil e (windowRow i).transversePhase))
    (hM : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      (M i e).toContinuousLinearMap = literalCenteredCoreReference e (windowRow i).transversePhase)
    (hTrace : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      ∀ u, ‖graphTailTrace u‖^2 ≤ (inner ℂ (sourceReferenceSign u) (A i e u)).im)
    (hGain : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      ‖normalizedRightBoundary.comp ((M i e).symm.toContinuousLinearMap.comp normalizedLeftBoundary)‖ < (2 : ℝ)) :
    NoFlatOn Class49.tensor.field (Set.Icc (physicalScale*(718/100)) (physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_normalizedPencil_injective
  intro i e he
  exact normalizedPencil_injective_of_signedTrace_and_gain e _ (A i e) (M i e)
    graphTailTrace normalizedRightBoundary normalizedLeftBoundary tailBoundarySign sourceReferenceSign
    (hA i e he) (hM i e he) leftBoundary_exact_factor rightBoundary_exact_factor
    tailBoundarySign_isSelfAdjoint tailBoundarySign_norm graphTailTrace_intertwines_sign
    (hTrace i e he) (hGain i e he)

end PeriodicAcoustic.Class63
