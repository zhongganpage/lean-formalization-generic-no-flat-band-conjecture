import PeriodicAcoustic.Class63RowCorePreconditioning
import PeriodicAcoustic.Class63LiteralStrongKernelBridge
import PeriodicAcoustic.Class63ForcedStrongGain

/-! A strict return gain for the preconditioned four-row core excludes
the original physical fiber at any transverse phase. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class63

open Class56 Class59

attribute [local instance] circleHaarMeasureSpace

def literalPreconditionedCoreForRow (r : WindowRow) (e : ℝ) :
    CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  preconditionedCoreForRow r e literalCenteredMaterial

def literalPreconditionedRightForRow (r : WindowRow) (e : ℝ) :
    CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  literalRightOperator.comp (coreWeightInverseForRow r e)

private theorem freeTransverseEnergy_eq_rowEnergy (r : WindowRow) (m : TransverseIndex) :
    Class37.freeTransverseEnergy 1 1 r.transversePhase m = transverseEnergy r m := by
  simp [Class37.freeTransverseEnergy,Class43.transverseQuadratic,Class43.transverseLatticeShift,
    transverseEnergy,Fin.sum_univ_two,Matrix.one_apply,add_comm,pow_two]

theorem physicalKernel_literal_preconditionedForRow (r : WindowRow) (e : ℝ) (u : formGraph 0)
    (hu : Class56.normalizedPencil e r.transversePhase u = 0) (hne : u ≠ 0) :
    ∃ (v f : CoreTransverseRows), v ≠ 0 ∧
      literalPreconditionedCoreForRow r e v = literalLeftOperator f ∧
      ‖f‖ ≤ (1/2 : ℝ)*‖literalPreconditionedRightForRow r e v‖ := by
  obtain ⟨x,f,y,hx,hF,hDomain,hEq,hRight⟩ :=
    physicalKernel_literal_strong_stencil e r.transversePhase u hu hne
  simp only [freeTransverseEnergy_eq_rowEnergy] at hDomain hEq
  have hRow j m : (coreDetuningForRow r e m : ℂ)*x j m+literalCenteredMaterial x j m =
      literalLeftOperator f j m := by
    simpa only [literalCenteredMaterial_apply,literalLeftOperator_apply,coreDetuningForRow] using hEq j m
  obtain ⟨v,hv,hS⟩ := exists_preconditionedCoreForRow_solution_of_strong r e literalCenteredMaterial
    x (literalLeftOperator f) hDomain hRow
  have hy : y = literalRightOperator x := by
    apply PiLp.ext
    intro j
    apply lp.ext
    funext m
    change y j m = literalRightOperator x j m
    rw [literalRightOperator_apply]
    exact hRight j m
  refine ⟨v,f,fun hz => hx (by rw [← hv,hz,map_zero]),hS,?_⟩
  simpa only [hy,literalPreconditionedRightForRow,ContinuousLinearMap.comp_apply,hv] using hF

theorem not_flat_of_row_preconditioned_gain (r : WindowRow) (e : ℝ)
    (M : CoreTransverseRows ≃L[ℂ] CoreTransverseRows)
    (hM : M.toContinuousLinearMap = literalPreconditionedCoreForRow r e)
    (hGain : ‖(literalPreconditionedRightForRow r e).comp
      (M.symm.toContinuousLinearMap.comp literalLeftOperator)‖ < (2 : ℝ)) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  apply Class56.not_flat_of_normalizedPencil_injective e r.transversePhase
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra hne
  obtain ⟨v,f,hv,hEq,hF⟩ := physicalKernel_literal_preconditionedForRow r e u hu hne
  have h : M v = literalLeftOperator f := by
    change M.toContinuousLinearMap v = literalLeftOperator f
    rw [hM,hEq]
  exact hv (strongCentered_solution_zero_of_forcing_bound M literalLeftOperator
    (literalPreconditionedRightForRow r e) hGain h hF)

end PeriodicAcoustic.Class63
