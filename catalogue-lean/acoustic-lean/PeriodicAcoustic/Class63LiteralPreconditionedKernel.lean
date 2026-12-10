import PeriodicAcoustic.Class63LiteralStencilOperators
import PeriodicAcoustic.Class63LiteralStrongKernelBridge
import PeriodicAcoustic.Class63CoreReversePreconditioning
import PeriodicAcoustic.Class63ForcedStrongGain

/-! Bounded centered and weighted boundary operators in the strong
physical Fourier chart, with the actual no-flat implication. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

attribute [local instance] circleHaarMeasureSpace

private theorem freeTransverseEnergy_eq_transverseEnergy (i : Fin 7) (m : TransverseIndex) :
    Class37.freeTransverseEnergy 1 1 (windowRow i).transversePhase m = transverseEnergy (windowRow i) m := by
  simp [Class37.freeTransverseEnergy,Class43.transverseQuadratic,Class43.transverseLatticeShift,
    transverseEnergy,Fin.sum_univ_two,Matrix.one_apply,add_comm,pow_two]

theorem physicalKernel_literal_preconditioned (i : Fin 7) (e : ℝ) (u : formGraph 0)
    (hu : Class56.normalizedPencil e (windowRow i).transversePhase u = 0) (hne : u ≠ 0) :
    ∃ (v f : CoreTransverseRows), v ≠ 0 ∧ literalPreconditionedCore i e v = literalLeftOperator f ∧
      ‖f‖ ≤ (1/2 : ℝ)*‖literalPreconditionedRight i e v‖ := by
  obtain ⟨x,f,y,hx,hF,hDomain,hEq,hRight⟩ :=
    physicalKernel_literal_strong_stencil e (windowRow i).transversePhase u hu hne
  simp only [freeTransverseEnergy_eq_transverseEnergy] at hDomain hEq
  have hRow r m : (coreKineticParameter i e m : ℂ)*x r m+literalCenteredMaterial x r m =
      literalLeftOperator f r m := by
    simpa only [literalCenteredMaterial_apply,literalLeftOperator_apply,coreKineticParameter] using hEq r m
  obtain ⟨v,hv,hS⟩ :=
    exists_preconditionedCore_solution_of_strong i e literalCenteredMaterial x (literalLeftOperator f) hDomain hRow
  have hy : y = literalRightOperator x := by
    apply PiLp.ext
    intro r
    apply lp.ext
    funext m
    change y r m = literalRightOperator x r m
    rw [literalRightOperator_apply]
    exact hRight r m
  refine ⟨v,f,fun hz => hx (by rw [← hv,hz,map_zero]),hS,?_⟩
  simpa only [hy,literalPreconditionedRight,ContinuousLinearMap.comp_apply,hv] using hF

/-- A strict return gain of the actual bounded preconditioned core
excludes the original physical pencil throughout the seven panels. -/
theorem noFlatOn_middle_of_literal_preconditioned_gain
    (hGain : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      ∃ M : CoreTransverseRows ≃L[ℂ] CoreTransverseRows,
        M.toContinuousLinearMap = literalPreconditionedCore i e ∧
        ‖(literalPreconditionedRight i e).comp (M.symm.toContinuousLinearMap.comp literalLeftOperator)‖ < (2 : ℝ)) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_normalizedPencil_injective
  intro i e he
  obtain ⟨M,hM,hG⟩ := hGain i e he
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra hne
  obtain ⟨v,f,hv,hEq,hF⟩ := physicalKernel_literal_preconditioned i e u hu hne
  have h : M v = literalLeftOperator f := by
    change M.toContinuousLinearMap v = literalLeftOperator f
    rw [hM,hEq]
  exact hv (strongCentered_solution_zero_of_forcing_bound M literalLeftOperator
    (literalPreconditionedRight i e) hG h hF)

end PeriodicAcoustic.Class63
