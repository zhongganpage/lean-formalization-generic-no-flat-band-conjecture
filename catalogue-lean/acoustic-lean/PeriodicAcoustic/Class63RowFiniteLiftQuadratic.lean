import PeriodicAcoustic.Class63RowFiniteCore
import PeriodicAcoustic.Class63FiniteLiftQuadratic

/-! The physical four-row lift pairs the arbitrary-phase centered core
with the original full boundary norms. -/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class63

open Class59

private theorem finiteCoreKineticForRow_adjoint (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ) :
    (finiteCoreKineticForRow S r e).adjoint = finiteCoreKineticForRow S r e := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [finiteCoreKineticForRow,finiteRowsDiagonal_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

private theorem finiteLiftCopy_freeForRow (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (x : FiniteLiftRows S) (b : Bool) :
    finiteLiftCopy S (finiteLiftFree S r e x) b =
      -finiteCoreKineticForRow S r e (finiteLiftCopy S x (!b)) := by
  apply PiLp.ext
  intro j
  simp only [finiteLiftCopy_apply,finiteLiftFree_apply,finiteCoreKineticForRow,PiLp.neg_apply,
    finiteRowsDiagonal_apply,coreDetuningForRow]
  change ((e-transverseEnergy r j.2.val : ℝ) : ℂ) * x ((!b,j.1),j.2) =
    -(((transverseEnergy r j.2.val-e : ℝ) : ℂ) * x ((!b,j.1),j.2))
  push_cast
  ring

private theorem finiteLiftCopy_operatorForRow_false (S : Finset TransverseIndex) (r : WindowRow)
    (e : ℝ) (x : FiniteLiftRows S) :
    finiteLiftCopy S (finiteLiftOperator S r e x) false =
      (-1/2 : ℂ) • finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator)
        (finiteLiftCopy S x false) -
        (finiteCenteredCoreForRow S r e).adjoint (finiteLiftCopy S x true) := by
  rw [finiteLiftOperator,add_apply,finiteLiftCopy_add,finiteLiftCopy_freeForRow,
    finiteLiftCopy_compressPotential,liftPotentialOperator_false,liftCopy_finiteRowsInsert,
    liftCopy_finiteRowsInsert,map_sub,map_smul,finiteCenteredCoreForRow,map_add,
    finiteCoreKineticForRow_adjoint,finiteRowsCompress_adjoint,add_apply]
  change -finiteCoreKineticForRow S r e (finiteLiftCopy S x true) +
      ((-1/2 : ℂ) • finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator)
        (finiteLiftCopy S x false) -
        finiteRowsCompress S literalCenteredMaterial.adjoint (finiteLiftCopy S x true)) = _
  abel

private theorem finiteLiftCopy_operatorForRow_true (S : Finset TransverseIndex) (r : WindowRow)
    (e : ℝ) (x : FiniteLiftRows S) :
    finiteLiftCopy S (finiteLiftOperator S r e x) true =
      -finiteCenteredCoreForRow S r e (finiteLiftCopy S x false) +
      (-1/2 : ℂ) • finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint)
        (finiteLiftCopy S x true) := by
  rw [finiteLiftOperator,add_apply,finiteLiftCopy_add,finiteLiftCopy_freeForRow,
    finiteLiftCopy_compressPotential,liftPotentialOperator_true,liftCopy_finiteRowsInsert,
    liftCopy_finiteRowsInsert,map_add,map_neg,map_smul,finiteCenteredCoreForRow,add_apply]
  change -finiteCoreKineticForRow S r e (finiteLiftCopy S x false) +
      (-finiteRowsCompress S literalCenteredMaterial (finiteLiftCopy S x false)+
        (-1/2 : ℂ) • finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint)
          (finiteLiftCopy S x true)) = _
  abel

theorem finiteLiftOperatorForRow_re_inner (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (u : FiniteLiftRows S) :
    let x := finiteLiftCopy S u false
    let y := finiteLiftCopy S u true
    (inner ℂ u (finiteLiftOperator S r e u)).re =
      -2*(inner ℂ y (finiteCenteredCoreForRow S r e x)).re -
        (1/2 : ℝ)*(‖literalRightOperator (finiteRowsInsert S x)‖^2 +
          ‖literalLeftOperator.adjoint (finiteRowsInsert S y)‖^2) := by
  intro x y
  have hR : (inner ℂ x (finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator) x)).re =
      ‖literalRightOperator (finiteRowsInsert S x)‖^2 := by
    rw [inner_finiteRowsCompress,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (literalRightOperator (finiteRowsInsert S x))).symm
  have hL : (inner ℂ y (finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint) y)).re =
      ‖literalLeftOperator.adjoint (finiteRowsInsert S y)‖^2 := by
    rw [inner_finiteRowsCompress,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (literalLeftOperator.adjoint (finiteRowsInsert S y))).symm
  have hM : (inner ℂ x ((finiteCenteredCoreForRow S r e).adjoint y)).re =
      (inner ℂ y (finiteCenteredCoreForRow S r e x)).re := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_re_symm (𝕜 := ℂ) (finiteCenteredCoreForRow S r e x) y
  have hScalar (v : FiniteCoreRows S) (Z : FiniteCoreRows S →L[ℂ] FiniteCoreRows S) :
      (inner ℂ v ((-1/2 : ℂ) • Z v)).re = (-1/2 : ℝ)*(inner ℂ v (Z v)).re := by
    rw [show (-1/2 : ℂ) = (↑(-1/2 : ℝ) : ℂ) by norm_num,
      inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [finiteLiftCopy_inner,finiteLiftCopy_operatorForRow_false,finiteLiftCopy_operatorForRow_true]
  change (inner ℂ x ((-1/2 : ℂ) • finiteRowsCompress S
      (literalRightOperator.adjoint.comp literalRightOperator) x -
        (finiteCenteredCoreForRow S r e).adjoint y) +
    inner ℂ y (-finiteCenteredCoreForRow S r e x + (-1/2 : ℂ) • finiteRowsCompress S
      (literalLeftOperator.comp literalLeftOperator.adjoint) y)).re = _
  simp only [inner_sub_right,inner_add_right,inner_neg_right,Complex.sub_re,Complex.add_re,
    Complex.neg_re,hScalar,hR,hL,hM]
  ring

end PeriodicAcoustic.Class63
