import PeriodicAcoustic.Class53CoerciveComparisons
import PeriodicAcoustic.Class39ShellMatrix
import PeriodicAcoustic.CoerciveInverse

/-! The actual C053 shifted graph operators. Retention inserts an
orthogonal Fourier projection between the two stencil factors. -/

noncomputable section

open UnitAddTorus Filter
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

def matrixStencilGraphMap (L : MatrixStencil) (k : Phase) (i : Fin 3) :
    formGraph k →L[ℂ] CellL2 :=
  ∑ j, (Class52.stencilOperator (L.map fun p => (p.1,p.2 i j))).comp (formGraphGrad k j)

theorem matrixStencilGraphMap_apply (L : MatrixStencil) (k : Phase) (i : Fin 3) (u : formGraph k) :
    matrixStencilGraphMap L k i u = matrixStencilApply L (formGraphEquiv k u).grad i := by
  simp only [matrixStencilGraphMap,sum_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem matrixStencilGraphMap_coeff (L : MatrixStencil) (k : Phase) (i : Fin 3) (u : formGraph k)
    (l : Index) :
    mFourierCoeff (matrixStencilGraphMap L k i u) l =
      matrixStencilRow L k (mFourierCoeff (formGraphValue k u)) l i := by
  rw [matrixStencilGraphMap_apply,matrixStencilApply_grad_coefficient]
  rfl

def constantMatrixGraphOperator (C : MaterialMatrix) (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  ∑ i, ∑ j, (C i j) • (formGraphGrad k i).adjoint.comp (formGraphGrad k j)

def matrixGraphMass (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  (formGraphValue k).adjoint.comp (formGraphValue k)

def matrixSquareGraphOperator {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  ∑ s, (D.weight s : ℂ) • ∑ i,
    (matrixStencilGraphMap (D.factor s) k i).adjoint.comp (matrixStencilGraphMap (D.factor s) k i)

def retainedMatrixSquareGraphOperator {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (F : Finset Index) (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  ∑ s, (D.weight s : ℂ) • ∑ i,
    (matrixStencilGraphMap (D.factor s) k i).adjoint.comp
      ((Class39.finiteFourierShellProjection (retainedMatrixOutputs (D.factor s) F)).comp
        (matrixStencilGraphMap (D.factor s) k i))

/-- The positive real shift is added to the true matrix square form. -/
def matrixGraphOperator {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (k : Phase) (shift : ℝ) : formGraph k →L[ℂ] formGraph k :=
  constantMatrixGraphOperator D.constant k+matrixSquareGraphOperator D k+(shift : ℂ) • matrixGraphMass k

/-- The same positive shift, using only wholly retained stencil outputs. -/
def retainedMatrixGraphOperator {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (F : Finset Index) (k : Phase) (shift : ℝ) : formGraph k →L[ℂ] formGraph k :=
  constantMatrixGraphOperator D.constant k+retainedMatrixSquareGraphOperator D F k+
    (shift : ℂ) • matrixGraphMass k

private theorem finiteShellProjection_fix (O : Finset Index) (f : CellL2)
    (hf : ∀ l ∉ O, mFourierCoeff f l = 0) : Class39.finiteFourierShellProjection O f = f := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext l
  simp only [mFourierBasis_repr,Class39.finiteFourierShellProjection_coeff]
  by_cases h : l ∈ O <;> simp [h,hf]

private theorem matrixStencilGraphMap_retained_fix (L : MatrixStencil) (k : Phase) (P F : Finset Index)
    (u : formGraph k) (hu : ∀ r ∉ P, mFourierCoeff (formGraphValue k u) r = 0)
    (hF : matrixTestNeighborhood L P ⊆ F) (i : Fin 3) :
    Class39.finiteFourierShellProjection (retainedMatrixOutputs L F) (matrixStencilGraphMap L k i u) =
      matrixStencilGraphMap L k i u := by
  apply finiteShellProjection_fix
  intro l hl
  have hn : l ∉ matrixReachedOutputs L P :=
    fun h => hl (testReached_retained_of_neighborhood L P F hF h)
  rw [matrixStencilGraphMap_coeff,← finiteMatrixStencilRow_eq_of_supported L k P _ hu]
  exact finiteMatrixStencilRow_zero_of_not_reached L k P _ l i hn

/-- Growing finite sets give exact eventual equality on every
finite-supported graph vector, with no uniform support restriction. -/
theorem eventually_retainedMatrixGraphOperator_eq_of_supported {ι α : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (s : Filter α) (F : α → Finset Index)
    (hExhaust : ∀ r : Index, ∀ᶠ a in s, r ∈ F a)
    (k : Phase) (shift : ℝ) (P : Finset Index) (u : formGraph k)
    (hu : ∀ r ∉ P, mFourierCoeff (formGraphValue k u) r = 0) :
    ∀ᶠ a in s, retainedMatrixGraphOperator D (F a) k shift u = matrixGraphOperator D k shift u := by
  classical
  let R : Finset Index := Finset.univ.biUnion fun j : ι => matrixTestNeighborhood (D.factor j) P
  filter_upwards [eventually_finset_subset_of_exhaustion s F hExhaust R] with a ha
  have hN (j : ι) : matrixTestNeighborhood (D.factor j) P ⊆ F a :=
    fun r hr => ha (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hr⟩)
  simp only [retainedMatrixGraphOperator,matrixGraphOperator,retainedMatrixSquareGraphOperator,
    matrixSquareGraphOperator,add_apply,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,
    matrixStencilGraphMap_retained_fix _ k P (F a) u hu (hN _)]

private theorem finiteShellProjection_norm_le (O : Finset Index) :
    ‖Class39.finiteFourierShellProjection O‖ ≤ 1 := by
  classical
  unfold Class39.finiteFourierShellProjection labelL2Projection
  exact Submodule.starProjection_norm_le _

private theorem adjoint_projection_comp_norm_le {k : Phase} (O : Finset Index)
    (T : formGraph k →L[ℂ] CellL2) :
    ‖T.adjoint.comp ((Class39.finiteFourierShellProjection O).comp T)‖ ≤ ‖T.adjoint‖*‖T‖ := by
  let Q := Class39.finiteFourierShellProjection O
  have hQ : ‖Q.comp T‖ ≤ ‖T‖ := by
    apply (Q.opNorm_comp_le T).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (finiteShellProjection_norm_le O) (norm_nonneg T)
  exact (T.adjoint.opNorm_comp_le (Q.comp T)).trans
    (mul_le_mul_of_nonneg_left hQ (norm_nonneg T.adjoint))

/-- A uniform graph-norm bound for all the finite retained operators. -/
theorem exists_uniform_retainedMatrixGraphOperator_norm_le {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) (shift : ℝ) :
    ∃ B : ℝ, ∀ F : Finset Index, ‖retainedMatrixGraphOperator D F k shift‖ ≤ B := by
  let C := constantMatrixGraphOperator D.constant k
  let M := (shift : ℂ) • matrixGraphMass k
  let T (j : ι) (i : Fin 3) := matrixStencilGraphMap (D.factor j) k i
  let B := ∑ j, ‖(D.weight j : ℂ)‖*(∑ i, ‖(T j i).adjoint‖*‖T j i‖)
  refine ⟨‖C‖+B+‖M‖,fun F => ?_⟩
  let K (j : ι) (i : Fin 3) := (T j i).adjoint.comp
    ((Class39.finiteFourierShellProjection (retainedMatrixOutputs (D.factor j) F)).comp (T j i))
  have hSq : ‖retainedMatrixSquareGraphOperator D F k‖ ≤ B := by
    change ‖∑ j, (D.weight j : ℂ) • ∑ i, K j i‖ ≤ B
    apply (norm_sum_le Finset.univ (fun j => (D.weight j : ℂ) • ∑ i, K j i)).trans
    apply Finset.sum_le_sum
    intro j _
    have hK : ‖∑ i, K j i‖ ≤ ∑ i, ‖(T j i).adjoint‖*‖T j i‖ :=
      (norm_sum_le Finset.univ (K j)).trans
        (Finset.sum_le_sum fun i _ => adjoint_projection_comp_norm_le _ (T j i))
    exact (ContinuousLinearMap.opNorm_smul_le (D.weight j : ℂ) (∑ i, K j i)).trans
      (mul_le_mul_of_nonneg_left hK (norm_nonneg (D.weight j : ℂ)))
  change ‖C+retainedMatrixSquareGraphOperator D F k+M‖ ≤ _
  calc
    _ ≤ ‖C+retainedMatrixSquareGraphOperator D F k‖+‖M‖ :=
      ContinuousLinearMap.opNorm_add_le (C+retainedMatrixSquareGraphOperator D F k) M
    _ ≤ ‖C‖+‖retainedMatrixSquareGraphOperator D F k‖+‖M‖ :=
      add_le_add_left (ContinuousLinearMap.opNorm_add_le C
        (retainedMatrixSquareGraphOperator D F k)) ‖M‖
    _ ≤ _ := by linarith only [hSq]

end PeriodicAcoustic.Class53
