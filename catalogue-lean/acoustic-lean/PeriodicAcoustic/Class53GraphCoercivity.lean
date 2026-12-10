import PeriodicAcoustic.Class53MatrixGraphOperators

/-! The shifted graph operators realize the exact C053 quadratic forms
and share the same coercivity constant. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

private theorem finiteShellProjection_quadratic (O : Finset Index) (f : CellL2) :
    (inner ℂ f (Class39.finiteFourierShellProjection O f)).re =
      ∑ l ∈ O, ‖mFourierCoeff f l‖^2 := by
  let P := Class39.finiteFourierShellProjection O
  have h : HasSum (fun l => conj (mFourierCoeff f l)*mFourierCoeff (P f) l) (inner ℂ f (P f)) := by
    simpa only [MeasureTheory.L2.inner_def,RCLike.inner_apply'] using hasSum_prod_mFourierCoeff f (P f)
  have hs : HasSum (fun l => if l ∈ O then ‖mFourierCoeff f l‖^2 else 0)
      (inner ℂ f (P f)).re := by
    apply (Complex.reCLM.hasSum h).congr_fun
    intro l
    simp only [Complex.reCLM_apply,P,Class39.finiteFourierShellProjection_coeff]
    by_cases hl : l ∈ O
    · simp only [hl,ite_true,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    · simp [hl]
  rw [← hs.tsum_eq]
  exact (tsum_eq_sum (s := O) (fun l hl => ite_eq_right hl)).trans
    (Finset.sum_congr rfl fun l hl => ite_eq_left hl)

private theorem constantMatrixGraphOperator_quadratic (C : MaterialMatrix) (k : Phase)
    (u : formGraph k) :
    (inner ℂ u (constantMatrixGraphOperator C k u)).re =
      constantMatrixEnergy C (formGraphEquiv k u) := by
  have h (i j : Fin 3) :
      inner ℂ u ((C i j) • (formGraphGrad k i).adjoint (formGraphGrad k j u)) =
        C i j*inner ℂ ((formGraphEquiv k u).grad i) ((formGraphEquiv k u).grad j) := by
    rw [inner_smul_right u ((formGraphGrad k i).adjoint (formGraphGrad k j u)) (C i j),
      ContinuousLinearMap.adjoint_inner_right (formGraphGrad k i) u (formGraphGrad k j u)]
    rfl
  simp only [constantMatrixGraphOperator,constantMatrixEnergy,sum_apply,
    smul_apply,ContinuousLinearMap.comp_apply,inner_sum,h]

private theorem shiftMatrixGraphMass_quadratic (k : Phase) (u : formGraph k) (shift : ℝ) :
    (inner ℂ u (((shift : ℂ) • matrixGraphMass k) u)).re =
      shift*‖formGraphValue k u‖^2 := by
  let V := formGraphValue k
  change (inner ℂ u ((shift : ℂ) • V.adjoint (V u))).re = _
  rw [inner_smul_right u (V.adjoint (V u)) (shift : ℂ),
    ContinuousLinearMap.adjoint_inner_right V u (V u)]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,V]
  rw [← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner]

private theorem weighted_adjoint_sum_quadratic (k : Phase) (u : formGraph k) (w : ℝ)
    (T : Fin 3 → (formGraph k →L[ℂ] CellL2)) (Y : Fin 3 → CellL2) :
    (inner ℂ u ((w : ℂ) • ∑ i, (T i).adjoint (Y i))).re =
      w*∑ i, (inner ℂ (T i u) (Y i)).re := by
  rw [inner_smul_right u (∑ i, (T i).adjoint (Y i)) (w : ℂ)]
  simp only [inner_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg Complex.re
    (ContinuousLinearMap.adjoint_inner_right (T i) u (Y i))

private theorem matrixSquareGraphOperator_quadratic {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) (u : formGraph k) :
    (inner ℂ u (matrixSquareGraphOperator D k u)).re =
      ∑ j, D.weight j*∑ i, ‖matrixStencilApply (D.factor j) (formGraphEquiv k u).grad i‖^2 := by
  simp only [matrixSquareGraphOperator,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weighted_adjoint_sum_quadratic k u (D.weight j)
    (matrixStencilGraphMap (D.factor j) k) (fun i => matrixStencilGraphMap (D.factor j) k i u)]
  simp only [matrixStencilGraphMap_apply,← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner]

private theorem retainedMatrixSquareGraphOperator_quadratic {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (F : Finset Index) (k : Phase) (u : formGraph k) :
    (inner ℂ u (retainedMatrixSquareGraphOperator D F k u)).re =
      ∑ j, ∑ l ∈ retainedMatrixOutputs (D.factor j) F,
        D.weight j*∑ i, ‖matrixStencilRow (D.factor j) k (mFourierCoeff (formGraphValue k u)) l i‖^2 := by
  simp only [retainedMatrixSquareGraphOperator,sum_apply,
    smul_apply,ContinuousLinearMap.comp_apply,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weighted_adjoint_sum_quadratic k u (D.weight j) (matrixStencilGraphMap (D.factor j) k)
    (fun i => Class39.finiteFourierShellProjection (retainedMatrixOutputs (D.factor j) F)
      (matrixStencilGraphMap (D.factor j) k i u))]
  simp only [finiteShellProjection_quadratic,matrixStencilGraphMap_coeff]
  rw [Finset.sum_comm,Finset.mul_sum]

theorem matrixGraphOperator_quadratic {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) (shift : ℝ) (u : formGraph k) :
    (inner ℂ u (matrixGraphOperator D k shift u)).re =
      matrixWeakEnergy D.field (formGraphEquiv k u)+shift*‖formGraphValue k u‖^2 := by
  rw [matrixWeakEnergy_eq_operators]
  simp only [matrixGraphOperator,add_apply,inner_add_right,Complex.add_re,
    constantMatrixGraphOperator_quadratic,matrixSquareGraphOperator_quadratic,shiftMatrixGraphMass_quadratic]

theorem retainedMatrixGraphOperator_quadratic {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (F : Finset Index) (k : Phase) (shift : ℝ) (u : formGraph k) :
    (inner ℂ u (retainedMatrixGraphOperator D F k shift u)).re =
      retainedMatrixEnergy D F (formGraphEquiv k u)+shift*‖formGraphValue k u‖^2 := by
  simp only [retainedMatrixGraphOperator,add_apply,inner_add_right,Complex.add_re,
    constantMatrixGraphOperator_quadratic,retainedMatrixSquareGraphOperator_quadratic,
    shiftMatrixGraphMass_quadratic,retainedMatrixEnergy]
  rfl

/-- All retained shifted operators have the same graph-norm lower bound. -/
theorem retainedMatrixGraphOperator_coercive {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (a : ℝ) (hC : ConstantMatrixLower D.constant a)
    (F : Finset Index) (k : Phase) (shift : ℝ) (hShift : a ≤ shift) :
    ComplexCoercive (retainedMatrixGraphOperator D F k shift) a := by
  intro u
  rw [retainedMatrixGraphOperator_quadratic,formGraph_norm_sq]
  have hGrad := retainedMatrixEnergy_ge_grad D a hC F (formGraphEquiv k u)
  have hMass := mul_le_mul_of_nonneg_right hShift (sq_nonneg ‖formGraphValue k u‖)
  change a*(‖formGraphValue k u‖^2+∑ j, ‖(formGraphEquiv k u).grad j‖^2) ≤ _
  linarith only [hGrad,hMass]

theorem matrixGraphOperator_coercive {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (a : ℝ) (hC : ConstantMatrixLower D.constant a)
    (k : Phase) (shift : ℝ) (hShift : a ≤ shift) :
    ComplexCoercive (matrixGraphOperator D k shift) a := by
  intro u
  have h := retainedMatrixGraphOperator_coercive D a hC ∅ k shift hShift u
  rw [retainedMatrixGraphOperator_quadratic] at h
  rw [matrixGraphOperator_quadratic]
  exact h.trans (add_le_add_left (retainedMatrixEnergy_le_actual D ∅ (formGraphEquiv k u)) _)

end PeriodicAcoustic.Class53
