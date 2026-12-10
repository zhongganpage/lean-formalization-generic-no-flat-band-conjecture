import PeriodicAcoustic.Class63FiniteLiftBlocks

/-! The literal finite lift is self-adjoint, and its quadratic form uses
the two full boundary norms with the original negative centered block. -/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class63

open Class59

private theorem half_neg_conj : starRingEnd ℂ (-1/2 : ℂ) = (-1/2 : ℂ) := by
  rw [show (-1/2 : ℂ) = (↑(-1/2 : ℝ) : ℂ) by norm_num]
  exact Complex.conj_ofReal _

theorem liftCopy_inner (x y : LiftTransverseRows) :
    inner ℂ x y = inner ℂ (liftCopy x false) (liftCopy y false) +
      inner ℂ (liftCopy x true) (liftCopy y true) := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_bool,liftCopy]
  ac_rfl

theorem liftPotentialOperator_adjoint : liftPotentialOperator.adjoint = liftPotentialOperator := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [liftCopy_inner, liftCopy_inner, liftPotentialOperator_false, liftPotentialOperator_true,
    liftPotentialOperator_false, liftPotentialOperator_true]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,inner_neg_left,
    inner_neg_right,inner_smul_left,inner_smul_right,half_neg_conj,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  have hL (p q : CoreTransverseRows) :
      inner ℂ (literalLeftOperator (literalLeftOperator.adjoint p)) q =
        inner ℂ p (literalLeftOperator (literalLeftOperator.adjoint q)) :=
    (ContinuousLinearMap.adjoint_inner_right literalLeftOperator _ _).symm.trans
      (ContinuousLinearMap.adjoint_inner_left literalLeftOperator _ _)
  rw [hL]
  abel

theorem finiteLiftOperator_adjoint (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ) :
    (finiteLiftOperator S (windowRow i) e).adjoint = finiteLiftOperator S (windowRow i) e := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [finiteLiftCopy_inner,finiteLiftCopy_inner,finiteLiftCopy_operator_false,finiteLiftCopy_operator_true,
    finiteLiftCopy_operator_false,finiteLiftCopy_operator_true]
  have hR : (finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator)).adjoint =
      finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator) := by
    simp only [finiteRowsCompress_adjoint,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  have hL : (finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint)).adjoint =
      finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint) := by
    simp only [finiteRowsCompress_adjoint,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  have hRform (p q : FiniteCoreRows S) :
      inner ℂ (finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator) p) q =
        inner ℂ p (finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator) q) := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hR]
  have hLform (p q : FiniteCoreRows S) :
      inner ℂ (finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint) p) q =
        inner ℂ p (finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint) q) := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hL]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,inner_neg_left,
    inner_neg_right,inner_smul_left,inner_smul_right,half_neg_conj,hRform,hLform,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  abel

theorem finiteLiftOperator_re_inner (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (u : FiniteLiftRows S) :
    let x := finiteLiftCopy S u false
    let y := finiteLiftCopy S u true
    (inner ℂ u (finiteLiftOperator S (windowRow i) e u)).re =
      -2*(inner ℂ y (finiteCenteredCore S i e x)).re -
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
  have hM : (inner ℂ x ((finiteCenteredCore S i e).adjoint y)).re =
      (inner ℂ y (finiteCenteredCore S i e x)).re := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_re_symm (𝕜 := ℂ) (finiteCenteredCore S i e x) y
  have hScalar (v : FiniteCoreRows S) (Z : FiniteCoreRows S →L[ℂ] FiniteCoreRows S) :
      (inner ℂ v ((-1/2 : ℂ) • Z v)).re = (-1/2 : ℝ)*(inner ℂ v (Z v)).re := by
    rw [show (-1/2 : ℂ) = (↑(-1/2 : ℝ) : ℂ) by norm_num,
      inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [finiteLiftCopy_inner,finiteLiftCopy_operator_false,finiteLiftCopy_operator_true]
  change (inner ℂ x ((-1/2 : ℂ) • finiteRowsCompress S
      (literalRightOperator.adjoint.comp literalRightOperator) x -
        (finiteCenteredCore S i e).adjoint y) +
    inner ℂ y (-finiteCenteredCore S i e x + (-1/2 : ℂ) • finiteRowsCompress S
      (literalLeftOperator.comp literalLeftOperator.adjoint) y)).re = _
  simp only [inner_sub_right,inner_add_right,inner_neg_right,Complex.sub_re,Complex.add_re,
    Complex.neg_re,hScalar,hR,hL,hM]
  ring

end PeriodicAcoustic.Class63
