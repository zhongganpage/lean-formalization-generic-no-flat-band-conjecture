import PeriodicAcoustic.Class65MiddleFiniteTrial
import PeriodicAcoustic.Class65MiddleEndpointAssembly
import PeriodicAcoustic.Class63RowSectionLimit

/-! The remaining middle-window certificate obligation is the positive
eigenvalue count of each literal rational annulus lower matrix. -/

noncomputable section

namespace PeriodicAcoustic.Class65

open Class63

def MiddleInertiaRowsHavePositiveCount : Prop :=
  ∀ r ∈ middleWindowRows, r.isAnalytic = false →
    {j | 0 < (r.annulusLowerMatrix_isHermitian r.literalMiddleAnnulusCore).eigenvalues j}.ncard =
      4*r.literalMiddleAnnulusCore.card

set_option maxRecDepth 4096 in
theorem middleInertiaRowsExclude_of_positiveCount (hCounts : MiddleInertiaRowsHavePositiveCount) :
    MiddleInertiaRowsExclude := by
  intro r hr hInertia e he
  obtain ⟨d,hd,hSections⟩ :=
    r.exists_uniform_literalFiniteLiftGap_of_positiveCount hr hInertia (hCounts r hr hInertia)
  let b := 1+‖literalRightOperator‖
  let g := strictGainFactor d b
  have hb : 0 < b := by dsimp only [b]; positivity
  have hg : 0 < g ∧ g < 2 := strictGainFactor_pos_lt_two hd hb
  have hFinite (S : Finset TransverseIndex) (hS : r.literalMiddleAnnulusCore ⊆ S) :
      ∃ M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S,
        M.toContinuousLinearMap = finiteCenteredCoreForRow S r.liftPhaseRow e ∧
        (∀ x, d*‖x‖ ≤ ‖M x‖) ∧
        ‖(literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S))‖ ≤ g := by
    obtain ⟨P,hDim,hGap⟩ := hSections e he S hS
    exact exists_literalSectionForRow_equiv_of_positiveLift S r.liftPhaseRow e P d hd hDim hGap
  obtain ⟨M,hM,hGain⟩ := exists_literalPreconditionedCoreForRow_equiv_of_finiteSections
    r.liftPhaseRow e r.literalMiddleAnnulusCore d g hd hg.1.le hFinite
  exact not_flat_of_row_preconditioned_gain r.liftPhaseRow e M hM (hGain.trans_lt hg.2)

theorem noFlatOn_middle_and_high_of_positiveCount (hCounts : MiddleInertiaRowsHavePositiveCount) :
    NoFlatOn Class49.tensor.field (Set.Ici (Class56.physicalScale*(1238/100))) :=
  noFlatOn_middle_and_high_of_inertia_rows (middleInertiaRowsExclude_of_positiveCount hCounts)

end PeriodicAcoustic.Class65
