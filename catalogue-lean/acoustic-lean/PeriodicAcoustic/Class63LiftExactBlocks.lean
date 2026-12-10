import PeriodicAcoustic.Class63LiftBlockOperators

/-! Exact boundary Gram blocks and centered off-diagonal blocks of the
literal Hermitian lift. -/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class56 Class59

private theorem blockRowOperator_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : α → β → TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ)
    (B : β → γ → TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ) :
    (blockRowOperator A).comp (blockRowOperator B) =
      blockRowOperator (fun i j => ∑ k, (A i k).comp (B k j)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  simp only [ContinuousLinearMap.comp_apply,blockRowOperator_apply,map_sum,sum_apply]
  exact Finset.sum_comm

private theorem transverseStencilOperator_scale (c : GaussianRat) (L : TransverseStencil) :
    transverseStencilOperator (stencilScale c L) = c.toComplex • transverseStencilOperator L := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext m
  simp only [smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    transverseStencilOperator_apply,transverseStencilAction_scale]

private theorem transverseStencilOperator_mul (L R : TransverseStencil) :
    transverseStencilOperator (stencilMul L R) =
      (transverseStencilOperator L).comp (transverseStencilOperator R) := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext m
  simp only [ContinuousLinearMap.comp_apply,transverseStencilOperator_apply,transverseStencilAction_mul]
  congr 1
  funext n
  exact (transverseStencilOperator_apply R u n).symm

private theorem transverseStencilOperator_flatten {k : ℕ} (L : Fin k → TransverseStencil) :
    transverseStencilOperator (List.ofFn L).flatten = ∑ i, transverseStencilOperator (L i) := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext m
  have h {k : ℕ} (L : Fin k → TransverseStencil) :
      transverseStencilAction (List.ofFn L).flatten u m = ∑ i, transverseStencilAction (L i) u m := by
    induction k with
    | zero => simp [transverseStencilAction]
    | succ k ih => rw [List.ofFn_succ,List.flatten_cons,transverseStencilAction_append,ih,Fin.sum_univ_succ]
  simp only [transverseStencilOperator_apply,sum_apply,lp.coeFn_sum,
    Finset.sum_apply,h]

private theorem tailInvSqrt_sq (i : Fin 4) :
    ((Real.sqrt (tailWeight i : ℝ))⁻¹ : ℂ)*((Real.sqrt (tailWeight i : ℝ))⁻¹ : ℂ) =
      ((tailWeight i)⁻¹ : ℚ) := by
  have h : 0 ≤ (tailWeight i : ℝ) := by fin_cases i <;> norm_num [tailWeight]
  rw [← pow_two,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt h,Complex.ofReal_ratCast,Rat.cast_inv]

private theorem transverseStencilOperator_weighted_adjoint (i : Fin 4) (L : TransverseStencil) :
    (((Real.sqrt (tailWeight i : ℝ))⁻¹ : ℂ) • transverseStencilOperator L).adjoint =
      ((Real.sqrt (tailWeight i : ℝ))⁻¹ : ℂ) • transverseStencilOperator (stencilStar L) := by
  have h : star ((Real.sqrt (tailWeight i : ℝ))⁻¹ : ℂ) = ((Real.sqrt (tailWeight i : ℝ))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_inv]
  rw [← ContinuousLinearMap.star_eq_adjoint,star_smul,h,
    ContinuousLinearMap.star_eq_adjoint,transverseStencilOperator_adjoint]

theorem rightBoundaryGram_operator_eq :
    blockRowOperator (fun i j => transverseStencilOperator (rightBoundaryGramStencil i j)) =
      literalRightOperator.adjoint.comp literalRightOperator := by
  rw [literalRightOperator,blockRowOperator_adjoint,blockRowOperator_comp]
  congr 1
  funext i j
  change transverseStencilOperator (List.ofFn (fun t : Fin 4 =>
    stencilScale (QuadraticAlgebra.C ((tailWeight t)⁻¹))
      (stencilMul (stencilStar (rightBoundaryStencil t i)) (rightBoundaryStencil t j)))).flatten = _
  rw [transverseStencilOperator_flatten]
  apply Finset.sum_congr rfl
  intro t _
  rw [transverseStencilOperator_scale,GaussianRat.toComplex_real,transverseStencilOperator_mul,
    transverseStencilOperator_weighted_adjoint,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    smul_smul,tailInvSqrt_sq]

theorem leftBoundaryGram_operator_eq :
    blockRowOperator (fun i j => transverseStencilOperator (leftBoundaryGramStencil i j)) =
      literalLeftOperator.comp literalLeftOperator.adjoint := by
  rw [literalLeftOperator,blockRowOperator_adjoint,blockRowOperator_comp]
  congr 1
  funext i j
  change transverseStencilOperator (List.ofFn (fun t : Fin 4 =>
    stencilScale (QuadraticAlgebra.C ((tailWeight t)⁻¹))
      (stencilMul (leftBoundaryStencil i t) (stencilStar (leftBoundaryStencil j t))))).flatten = _
  rw [transverseStencilOperator_flatten]
  apply Finset.sum_congr rfl
  intro t _
  rw [transverseStencilOperator_scale,GaussianRat.toComplex_real,transverseStencilOperator_mul,
    transverseStencilOperator_weighted_adjoint,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    smul_smul,tailInvSqrt_sq]

private theorem liftedPotentialStencil_false_false (i j : Fin 4) :
    liftedPotentialStencil (false,i) (false,j) =
      stencilScale (QuadraticAlgebra.C (-1/2)) (rightBoundaryGramStencil i j) := rfl

private theorem liftedPotentialStencil_false_true (i j : Fin 4) :
    liftedPotentialStencil (false,i) (true,j) =
      stencilScale (QuadraticAlgebra.C (-1)) (stencilStar (centeredCoreStencil j i)) := rfl

private theorem liftedPotentialStencil_true_false (i j : Fin 4) :
    liftedPotentialStencil (true,i) (false,j) =
      stencilScale (QuadraticAlgebra.C (-1)) (centeredCoreStencil i j) := rfl

private theorem liftedPotentialStencil_true_true (i j : Fin 4) :
    liftedPotentialStencil (true,i) (true,j) =
      stencilScale (QuadraticAlgebra.C (-1/2)) (leftBoundaryGramStencil i j) := rfl

theorem liftPotentialOperator_false (u : LiftTransverseRows) :
    liftCopy (liftPotentialOperator u) false =
      (-1/2 : ℂ) • (literalRightOperator.adjoint.comp literalRightOperator) (liftCopy u false)-
        literalCenteredMaterial.adjoint (liftCopy u true) := by
  rw [← rightBoundaryGram_operator_eq,literalCenteredMaterial,blockRowOperator_adjoint]
  apply PiLp.ext
  intro i
  change liftPotentialOperator u (false,i) = _
  rw [liftPotentialOperator_eq_blockRowOperator,blockRowOperator_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [liftedPotentialStencil_false_false,liftedPotentialStencil_false_true,
    transverseStencilOperator_scale,GaussianRat.toComplex_real,
    Rat.cast_neg,Rat.cast_div,Rat.cast_one,smul_apply,PiLp.smul_apply,PiLp.sub_apply,
    blockRowOperator_apply,liftCopy,← transverseStencilOperator_adjoint]
  simp only [sub_eq_add_neg,Finset.smul_sum,neg_one_smul,Finset.sum_neg_distrib]
  ac_rfl

theorem liftPotentialOperator_true (u : LiftTransverseRows) :
    liftCopy (liftPotentialOperator u) true =
      -literalCenteredMaterial (liftCopy u false)+
        (-1/2 : ℂ) • (literalLeftOperator.comp literalLeftOperator.adjoint) (liftCopy u true) := by
  rw [← leftBoundaryGram_operator_eq,literalCenteredMaterial]
  apply PiLp.ext
  intro i
  change liftPotentialOperator u (true,i) = _
  rw [liftPotentialOperator_eq_blockRowOperator,blockRowOperator_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [liftedPotentialStencil_true_false,liftedPotentialStencil_true_true,
    transverseStencilOperator_scale,GaussianRat.toComplex_real,
    Rat.cast_neg,Rat.cast_div,Rat.cast_one,smul_apply,PiLp.smul_apply,
    PiLp.add_apply,PiLp.neg_apply,blockRowOperator_apply,liftCopy]
  simp only [Finset.smul_sum,neg_one_smul,Finset.sum_neg_distrib]
  ac_rfl

end PeriodicAcoustic.Class63
