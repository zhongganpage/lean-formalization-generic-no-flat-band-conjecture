import PeriodicAcoustic.Class63LiteralSectionGain
import PeriodicAcoustic.Class63LiteralPreconditionedKernel
import PeriodicAcoustic.Class63ProjectedReturnGainLimit

/-! Uniform quantitative finite-section estimates imply the exact
infinite centered gain tested by the original physical pencil. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class63

open Class59

theorem exists_literalPreconditionedCore_equiv_of_finiteSections (i : Fin 7) (e : ℝ) (seed : Finset TransverseIndex)
    (δ g : ℝ) (hδ : 0 < δ) (hg : 0 ≤ g)
    (hSections : ∀ S : Finset TransverseIndex, seed ⊆ S →
      ∃ M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S,
        M.toContinuousLinearMap = finiteCenteredCore S i e ∧
        (∀ x, δ*‖x‖ ≤ ‖M x‖) ∧
        ‖(literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S))‖ ≤ g) :
    ∃ M : CoreTransverseRows ≃L[ℂ] CoreTransverseRows,
      M.toContinuousLinearMap = literalPreconditionedCore i e ∧
      ‖(literalPreconditionedRight i e).comp (M.symm.toContinuousLinearMap.comp literalLeftOperator)‖ ≤ g := by
  let enlarge (S : Finset TransverseIndex) := seed ∪ S
  let P (S : Finset TransverseIndex) := coreMask (enlarge S)
  let A := literalPreconditionedCore i e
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
    exists_paddedLiteralSection_equiv (enlarge S) i e (M S) (hM S) δ hδ (hBound S)
  have hNorm (S : Finset TransverseIndex) : ‖P S‖ ≤ 1 := coreMask_norm_le _
  have hSelf (S : Finset TransverseIndex) : (P S).adjoint = P S := coreMask_selfAdjoint _
  have hBij : Function.Bijective A :=
    bijective_of_paddedSection_inverses atTop P A T K hK hNorm hSelf hStrong hT hInv
  let F := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hBij.injective)
    (LinearMap.range_eq_top.mpr hBij.surjective)
  refine ⟨F,rfl,?_⟩
  apply norm_returnGain_le_of_projected_sections atTop F T P literalLeftOperator
    (literalPreconditionedRight i e) K g hg hStrong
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
    change ‖(literalPreconditionedRight i e).comp
      ((T S).symm.toContinuousLinearMap.comp ((coreMask (enlarge S)).comp literalLeftOperator))‖ ≤ g
    rw [paddedLiteralSection_returnGain (enlarge S) i e (M S) _ (T S) (hTinv S)]
    exact hGain S

/-- Each panel may have its own positive inverse margin and strict gain
bound, provided both are uniform over its finite transverse sections. -/
theorem noFlatOn_middle_of_uniform_literal_finiteSections
    (hSections : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      ∃ (seed : Finset TransverseIndex) (δ g : ℝ), 0 < δ ∧ 0 ≤ g ∧ g < 2 ∧
        ∀ S : Finset TransverseIndex, seed ⊆ S →
          ∃ M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S,
            M.toContinuousLinearMap = finiteCenteredCore S i e ∧
            (∀ x, δ*‖x‖ ≤ ‖M x‖) ∧
            ‖(literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S))‖ ≤ g) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_literal_preconditioned_gain
  intro i e he
  obtain ⟨seed,δ,g,hδ,hg,hgStrict,h⟩ := hSections i e he
  obtain ⟨M,hM,hNorm⟩ := exists_literalPreconditionedCore_equiv_of_finiteSections i e seed δ g hδ hg h
  exact ⟨M,hM,hNorm.trans_lt hgStrict⟩

end PeriodicAcoustic.Class63
