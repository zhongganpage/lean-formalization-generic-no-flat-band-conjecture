import PeriodicAcoustic.Class63CorePreconditioning
import PeriodicAcoustic.Class63StencilConvolution

/-! The literal centered material and normalized boundary actions on
bounded transverse Fourier row spaces. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

def literalCenteredStencilAction (v : CoreTransverseRows) (i : Fin 4) (m : TransverseMode) : ℂ :=
  ∑ j, transverseStencilAction (centeredCoreStencil i j) (v j) m

def literalLeftStencilAction (f : CoreTransverseRows) (i : Fin 4) (m : TransverseMode) : ℂ :=
  ∑ j, transverseStencilAction (leftBoundaryStencil i j)
    (fun k => ((Real.sqrt (tailWeight j:ℝ))⁻¹:ℂ)*f j k) m

def literalRightStencilAction (v : CoreTransverseRows) (i : Fin 4) (m : TransverseMode) : ℂ :=
  ((Real.sqrt (tailWeight i:ℝ))⁻¹:ℂ)*∑ j, transverseStencilAction (rightBoundaryStencil i j) (v j) m

def stencilUnitShift (q : TransverseIndex) :
    TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ :=
  transverseBlockShift q (fun _ => 1) 1 (fun _ => ContinuousLinearMap.norm_id_le)

def transverseStencilOperator : TransverseStencil → TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ
  | [] => 0
  | p::L => p.2.toComplex • stencilUnitShift p.1+transverseStencilOperator L

theorem transverseStencilOperator_apply (L : TransverseStencil) (u : TransverseBlockL2 ℂ)
    (m : TransverseIndex) : transverseStencilOperator L u m = transverseStencilAction L u m := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [transverseStencilOperator,add_apply,lp.coeFn_add,Pi.add_apply,
      smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,stencilUnitShift,
      transverseBlockShift_apply,one_apply_eq_self,ih,transverseStencilAction,List.map_cons,List.sum_cons]

def literalCenteredMaterial : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  blockRowOperator fun i j => transverseStencilOperator (centeredCoreStencil i j)

def literalLeftOperator : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  blockRowOperator fun i j => ((Real.sqrt (tailWeight j : ℝ))⁻¹ : ℂ) •
    transverseStencilOperator (leftBoundaryStencil i j)

def literalRightOperator : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  blockRowOperator fun i j => ((Real.sqrt (tailWeight i : ℝ))⁻¹ : ℂ) •
    transverseStencilOperator (rightBoundaryStencil i j)

theorem literalCenteredMaterial_apply (u : CoreTransverseRows) (i : Fin 4) (m : TransverseIndex) :
    literalCenteredMaterial u i m = literalCenteredStencilAction u i m := by
  simp only [literalCenteredMaterial,blockRowOperator_apply,lp.coeFn_sum,Finset.sum_apply,
    transverseStencilOperator_apply,literalCenteredStencilAction]

theorem literalLeftOperator_apply (u : CoreTransverseRows) (i : Fin 4) (m : TransverseIndex) :
    literalLeftOperator u i m = literalLeftStencilAction u i m := by
  simp only [literalLeftOperator,blockRowOperator_apply,lp.coeFn_sum,Finset.sum_apply,
    smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    transverseStencilOperator_apply,literalLeftStencilAction,transverseStencilAction_mul_input]

theorem literalRightOperator_apply (u : CoreTransverseRows) (i : Fin 4) (m : TransverseIndex) :
    literalRightOperator u i m = literalRightStencilAction u i m := by
  simp only [literalRightOperator,blockRowOperator_apply,lp.coeFn_sum,Finset.sum_apply,
    smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    transverseStencilOperator_apply,literalRightStencilAction,Finset.mul_sum]

def literalPreconditionedCore (i : Fin 7) (e : ℝ) :
    CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  preconditionedCore i e literalCenteredMaterial

def literalPreconditionedRight (i : Fin 7) (e : ℝ) :
    CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  literalRightOperator.comp (coreWeightInverse i e)

end PeriodicAcoustic.Class63
