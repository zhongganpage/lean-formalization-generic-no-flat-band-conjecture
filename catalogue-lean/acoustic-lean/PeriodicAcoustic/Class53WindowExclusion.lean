import PeriodicAcoustic.Class53RetainedFiniteBlock
import PeriodicAcoustic.Class53PhysicalResolvent
import PeriodicAcoustic.Class54DistinctInputInertia

/-! A finite Class 53 comparison omits the entire certified real energy
window at the chosen physical phase. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators Matrix InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- The upper trial at the left energy and lower comparison at the
right energy are nonsingular and have the same negative count. -/
def MatchingEndpointInertia {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (k : Phase) (l u : ℝ) (FUpper FLower : Finset Index) : Prop :=
  let hU := finiteMatrixSquareMatrix_isHermitian D k l FUpper
    (fun j => matrixReachedOutputs (D.factor j) FUpper)
  let hL := finiteMatrixSquareMatrix_isHermitian D k u FLower
    (fun j => retainedMatrixOutputs (D.factor j) FLower)
  {i | hU.eigenvalues i < 0}.ncard = {i | hL.eigenvalues i < 0}.ncard ∧
    (∀ i, hU.eigenvalues i ≠ 0) ∧ (∀ i, hL.eigenvalues i ≠ 0)

private theorem matrixGraphOperator_energy_antitone {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) (w : formGraph k)
    {l u : ℝ} (h : l ≤ u) :
    (inner ℂ w (matrixGraphOperator D k (-u) w)).re ≤
      (inner ℂ w (matrixGraphOperator D k (-l) w)).re := by
  rw [matrixGraphOperator_quadratic, matrixGraphOperator_quadratic]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)) _

private theorem matrixGraphOperator_quadratic_upper_of_supported {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (F : Finset Index) (k : Phase) (E : ℝ) (w : formGraph k)
    (hSupp : ∀ r ∉ F, mFourierCoeff (formGraphValue k w) r = 0) :
    let A := finiteMatrixSquareMatrix D k E F (fun j => matrixReachedOutputs (D.factor j) F)
    let z := finiteGraphCoefficients k F w
    (inner ℂ w (matrixGraphOperator D k (-E) w)).re = (star z ⬝ᵥ A *ᵥ z).re := by
  let U := formGraphEquiv k w
  have hU := matrixWeakEnergy_eq_upper_of_supported D E U F hSupp
  have hz : (fun r : F => mFourierCoeff U.val r) = finiteGraphCoefficients k F w := by
    funext r
    exact (finiteGraphCoefficients_apply k F w r).symm
  rw [hz] at hU
  change matrixWeakEnergy D.field (formGraphEquiv k w) - E*‖formGraphValue k w‖^2 = _ at hU
  change (inner ℂ w (matrixGraphOperator D k (-E) w)).re = _
  rw [matrixGraphOperator_quadratic, finiteMatrixSquareMatrix_quadratic, neg_mul, ← sub_eq_add_neg]
  exact hU

/-- The fixed closed energy window has trivial full graph kernels when the
finite endpoint counts match, both endpoint matrices are nonsingular,
and the entire exterior constant diagonal is strictly above the window. -/
theorem matrixGraphOperator_kernel_zero_of_endpoint_inertia {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian) (k : Phase)
    (l u : ℝ) (FUpper FLower : Finset Index)
    (hExterior : ∀ r ∉ FLower, u < constantMatrixDiagonal D.constant k r)
    (hInertia : MatchingEndpointInertia D k l u FUpper FLower)
    (E : ℝ) (hE : E ∈ Icc l u) (w : formGraph k)
    (hw : matrixGraphOperator D k (-E) w = 0) : w = 0 := by
  classical
  let OUpper (j : ι) := matrixReachedOutputs (D.factor j) FUpper
  let OLower (j : ι) := retainedMatrixOutputs (D.factor j) FLower
  let ML := finiteMatrixSquareMatrix D k u FLower OLower
  let hU := finiteMatrixSquareMatrix_isHermitian D k l FUpper OUpper
  let hL := finiteMatrixSquareMatrix_isHermitian D k u FLower OLower
  change {i | hU.eigenvalues i < 0}.ncard = {i | hL.eigenvalues i < 0}.ncard ∧
    (∀ i, hU.eigenvalues i ≠ 0) ∧ (∀ i, hL.eigenvalues i ≠ 0) at hInertia
  obtain ⟨J, O, hNeg, hPos⟩ := Inertia.exists_matrix_inertia_comparisons_between
    hU hL hInertia.1 hInertia.2.1 hInertia.2.2
  let JGraph := (finiteGraphSynthesis k FUpper).comp J
  let Q := finiteGraphCoefficients k FLower
  let OGraph := O.comp Q
  have hUpper n (hn : n ≠ 0) :
      (inner ℂ (JGraph n) (matrixGraphOperator D k (-E) (JGraph n))).re < 0 := by
    apply (matrixGraphOperator_energy_antitone D k (JGraph n) hE.1).trans_lt
    have hSupp : ∀ r ∉ FUpper, mFourierCoeff (formGraphValue k (JGraph n)) r = 0 :=
      finiteGraphSynthesis_mem k FUpper (J n)
    have hnCoeffs : finiteGraphCoefficients k FUpper (JGraph n) = J n :=
      finiteGraphCoefficients_synthesis k FUpper (J n)
    rw [matrixGraphOperator_quadratic_upper_of_supported D FUpper k l (JGraph n) hSupp,
      hnCoeffs]
    exact hNeg n hn
  have hLower (v : formGraph k) (hv : v ≠ 0) (hvO : OGraph v = 0) :
      0 < (inner ℂ v (matrixGraphOperator D k (-E) v)).re := by
    apply lt_of_lt_of_le _ (matrixGraphOperator_energy_antitone D k v hE.2)
    have hOrder : (inner ℂ v (retainedMatrixGraphOperator D FLower k (-u) v)).re ≤
        (inner ℂ v (matrixGraphOperator D k (-u) v)).re := by
      rw [retainedMatrixGraphOperator_quadratic, matrixGraphOperator_quadratic]
      exact add_le_add_left (retainedMatrixEnergy_le_actual D FLower (formGraphEquiv k v)) _
    have hSplit := retainedMatrixGraphOperator_quadratic_split D FLower k u v
    change (inner ℂ v (retainedMatrixGraphOperator D FLower k (-u) v)).re =
      (star (Q v) ⬝ᵥ ML *ᵥ Q v).re +
        exteriorMatrixDiagonal D.constant k u FLower (mFourierCoeff (formGraphValue k v)) at hSplit
    rw [hSplit] at hOrder
    by_cases hQ : Q v = 0
    · have hOutside : ∃ r ∉ FLower, mFourierCoeff (formGraphValue k v) r ≠ 0 := by
        by_contra! hAll
        apply hv
        apply formGraph_zero_of_value_zero
        apply mFourierBasis.repr.injective
        apply lp.ext
        funext r
        simp only [mFourierBasis_repr, map_zero, lp.coeFn_zero, Pi.zero_apply]
        by_cases hr : r ∈ FLower
        · exact (finiteGraphCoefficients_apply k FLower v ⟨r, hr⟩).symm.trans (congrFun hQ ⟨r, hr⟩)
        · exact hAll r hr
      have hP := exteriorMatrixDiagonal_pos_of_outside D.constant u (formGraphEquiv k v)
        FLower hExterior hOutside
      change 0 < exteriorMatrixDiagonal D.constant k u FLower (mFourierCoeff (formGraphValue k v)) at hP
      simp [hQ] at hOrder
      exact hP.trans_le hOrder
    · have hNonneg : 0 ≤ exteriorMatrixDiagonal D.constant k u FLower
          (mFourierCoeff (formGraphValue k v)) := by
        apply tsum_nonneg
        intro r
        exact mul_nonneg (sub_nonneg.mpr (hExterior r r.property).le) (sq_nonneg _)
      exact (add_pos_of_pos_of_nonneg (hPos (Q v) hQ hvO) hNonneg).trans_le hOrder
  exact Inertia.kernel_zero_of_comparison (matrixGraphOperator D k (-E)).toLinearMap
    (matrixGraphOperator_isSelfAdjoint D hHerm k (-E)).isSymmetric JGraph OGraph hUpper hLower w hw

/-- The finite Class 53 comparison excludes every energy in its closed
window at the same real physical phase. -/
theorem not_present_of_endpoint_inertia {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    (hField : ∀ x, D.field x = Matrix.of (fun i j => (A x i j : ℂ)))
    (k : Phase) (l u : ℝ) (FUpper FLower : Finset Index)
    (hExterior : ∀ r ∉ FLower, u < constantMatrixDiagonal D.constant k r)
    (hInertia : MatchingEndpointInertia D k l u FUpper FLower) :
    ∀ E ∈ Icc l u, ¬ Present A k E := by
  intro E hE
  rw [present_iff_formPencil_kernel A hA E k]
  rintro ⟨w, hw, hKernel⟩
  let Q := (formGraphShift 0 k).toContinuousLinearMap
  let G := matrixGraphOperator D k (-E)
  have hOperator : Q.adjoint.comp (G.comp Q) = formPencil A hA E k := by
    simpa only [neg_neg] using matrixGraphOperator_shear_eq_formPencil D hHerm A hA hs hField k (-E)
  have hAdjoint : Q.adjoint (G (Q w)) = 0 :=
    (congrArg (fun T : formGraph 0 →L[ℂ] formGraph 0 => T w) hOperator).trans hKernel
  have hG : G (Q w) = 0 := by
    apply ext_inner_left ℂ
    intro v
    obtain ⟨x, rfl⟩ := (formGraphShift 0 k).surjective v
    change inner ℂ (Q x) (G (Q w)) = inner ℂ (Q x) 0
    rw [← ContinuousLinearMap.adjoint_inner_right Q x (G (Q w)), hAdjoint,
      inner_zero_right, inner_zero_right]
  have hQ := matrixGraphOperator_kernel_zero_of_endpoint_inertia
    D hHerm k l u FUpper FLower hExterior hInertia E hE (Q w) hG
  exact hw ((formGraphShift 0 k).injective (hQ.trans (map_zero Q).symm))

end PeriodicAcoustic.Class53

