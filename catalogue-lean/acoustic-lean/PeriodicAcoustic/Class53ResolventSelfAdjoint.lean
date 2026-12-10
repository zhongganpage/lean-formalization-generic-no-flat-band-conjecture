import PeriodicAcoustic.Class53RetainedResolventConvergence

/-! Self-adjointness and compactness of the physical Class 53 resolvents
at every real graph phase. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

private theorem adjointSandwich_isSelfAdjoint
    {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ G] [InnerProductSpace ℂ H] [CompleteSpace G] [CompleteSpace H]
    (T : G →L[ℂ] H) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (T.adjoint.comp (A.comp T)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hAdj : A.adjoint = A := hA
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    hAdj, ContinuousLinearMap.comp_assoc]

private theorem sum_isSelfAdjoint
    {G ι : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [Fintype ι] (T : ι → G →L[ℂ] G) (hT : ∀ i, IsSelfAdjoint (T i)) :
    IsSelfAdjoint (∑ i, T i) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sum]
  exact Finset.sum_congr rfl fun i _ => hT i

private theorem real_smul_isSelfAdjoint
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (w : ℝ) {T : G →L[ℂ] G} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint ((w : ℂ) • T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, Complex.conj_ofReal]
  exact congrArg (fun R : G →L[ℂ] G => (w : ℂ) • R) hT
/-- The constant matrix term on the graph is self-adjoint for Hermitian
material coefficients. -/
theorem constantMatrixGraphOperator_isSelfAdjoint (C : MaterialMatrix) (hC : C.IsHermitian)
    (k : Phase) : IsSelfAdjoint (constantMatrixGraphOperator C k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change inner ℂ (constantMatrixGraphOperator C k u) v =
    inner ℂ u (constantMatrixGraphOperator C k v)
  let T := formGraphGrad k
  have hLeft (i j : Fin 3) :
      inner ℂ ((C i j) • (T i).adjoint (T j u)) v =
        C j i * inner ℂ (T j u) (T i v) := by
    rw [inner_smul_left ((T i).adjoint (T j u)) v (C i j),
      ContinuousLinearMap.adjoint_inner_left (T i) v (T j u)]
    exact congrArg (fun c : ℂ => c * inner ℂ (T j u) (T i v)) (hC.apply j i)
  have hRight (i j : Fin 3) :
      inner ℂ u ((C i j) • (T i).adjoint (T j v)) =
        C i j * inner ℂ (T i u) (T j v) := by
    rw [inner_smul_right u ((T i).adjoint (T j v)) (C i j),
      ContinuousLinearMap.adjoint_inner_right (T i) u (T j v)]
  calc
    inner ℂ (constantMatrixGraphOperator C k u) v =
        ∑ i, ∑ j, C j i * inner ℂ (T j u) (T i v) := by
      simp only [constantMatrixGraphOperator, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, sum_inner]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hLeft i j
    _ = ∑ i, ∑ j, C i j * inner ℂ (T i u) (T j v) := Finset.sum_comm
    _ = inner ℂ u (constantMatrixGraphOperator C k v) := by
      symm
      simp only [constantMatrixGraphOperator, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, inner_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hRight i j

private theorem matrixGraphMass_isSelfAdjoint (k : Phase) :
    IsSelfAdjoint (matrixGraphMass k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [matrixGraphMass, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

private theorem matrixSquareGraphOperator_isSelfAdjoint {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) :
    IsSelfAdjoint (matrixSquareGraphOperator D k) := by
  unfold matrixSquareGraphOperator
  apply sum_isSelfAdjoint
  intro s
  apply real_smul_isSelfAdjoint
  apply sum_isSelfAdjoint
  intro i
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

private theorem retainedMatrixSquareGraphOperator_isSelfAdjoint {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (F : Finset Index) (k : Phase) :
    IsSelfAdjoint (retainedMatrixSquareGraphOperator D F k) := by
  unfold retainedMatrixSquareGraphOperator
  apply sum_isSelfAdjoint
  intro s
  apply real_smul_isSelfAdjoint
  apply sum_isSelfAdjoint
  intro i
  exact adjointSandwich_isSelfAdjoint _ _ (isSelfAdjoint_starProjection _)

theorem matrixGraphOperator_isSelfAdjoint {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian) (k : Phase) (shift : ℝ) :
    IsSelfAdjoint (matrixGraphOperator D k shift) :=
  ((constantMatrixGraphOperator_isSelfAdjoint D.constant hHerm k).add
    (matrixSquareGraphOperator_isSelfAdjoint D k)).add
    (real_smul_isSelfAdjoint shift (matrixGraphMass_isSelfAdjoint k))

theorem retainedMatrixGraphOperator_isSelfAdjoint {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian) (F : Finset Index)
    (k : Phase) (shift : ℝ) :
    IsSelfAdjoint (retainedMatrixGraphOperator D F k shift) :=
  ((constantMatrixGraphOperator_isSelfAdjoint D.constant hHerm k).add
    (retainedMatrixSquareGraphOperator_isSelfAdjoint D F k)).add
    (real_smul_isSelfAdjoint shift (matrixGraphMass_isSelfAdjoint k))

private theorem coerciveInverse_isSelfAdjoint
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {A : G →L[ℂ] G} (hA : IsSelfAdjoint A) {a : ℝ} (ha : 0 < a)
    (hCoercive : ComplexCoercive A a) :
    IsSelfAdjoint (hCoercive.equiv ha).symm.toContinuousLinearMap := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hA ⊢
  intro x y
  let J := hCoercive.equiv ha
  have h := hA (J.symm x) (J.symm y)
  change inner ℂ (J (J.symm x)) (J.symm y) = inner ℂ (J.symm x) (J (J.symm y)) at h
  change inner ℂ (J.symm x) y = inner ℂ x (J.symm y)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm

private theorem physicalSandwich_isSelfAdjoint
    {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ G] [InnerProductSpace ℂ H] [CompleteSpace G] [CompleteSpace H]
    (V : G →L[ℂ] H) {K : G →L[ℂ] G} (hK : IsSelfAdjoint K) :
    IsSelfAdjoint (V.comp (K.comp V.adjoint)) := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using adjointSandwich_isSelfAdjoint V.adjoint K hK

/-- The shifted resolvent of the complete matrix-square form on physical
L², without a finite cutoff on the form domain. -/
def matrixResolvent {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (k : Phase) {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) : CellL2 →L[ℂ] CellL2 :=
  let V := formGraphValue k
  let h := matrixGraphOperator_coercive D a hC k shift hShift
  V.comp ((h.equiv ha).symm.toContinuousLinearMap.comp V.adjoint)

/-- The shifted physical resolvent after retaining the designated Fourier
square outputs, with the full constant part and graph domain. -/
def retainedMatrixResolvent {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (F : Finset Index) (k : Phase) {a : ℝ} (ha : 0 < a)
    (hC : ConstantMatrixLower D.constant a) (shift : ℝ) (hShift : a ≤ shift) :
    CellL2 →L[ℂ] CellL2 :=
  let V := formGraphValue k
  let h := retainedMatrixGraphOperator_coercive D a hC F k shift hShift
  V.comp ((h.equiv ha).symm.toContinuousLinearMap.comp V.adjoint)

theorem matrixResolvent_isSelfAdjoint {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian) (k : Phase)
    {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) :
    IsSelfAdjoint (matrixResolvent D k ha hC shift hShift) :=
  physicalSandwich_isSelfAdjoint (formGraphValue k)
    (coerciveInverse_isSelfAdjoint (matrixGraphOperator_isSelfAdjoint D hHerm k shift) ha
      (matrixGraphOperator_coercive D a hC k shift hShift))

theorem retainedMatrixResolvent_isSelfAdjoint {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian) (F : Finset Index)
    (k : Phase) {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) :
    IsSelfAdjoint (retainedMatrixResolvent D F k ha hC shift hShift) :=
  physicalSandwich_isSelfAdjoint (formGraphValue k)
    (coerciveInverse_isSelfAdjoint (retainedMatrixGraphOperator_isSelfAdjoint D hHerm F k shift) ha
      (retainedMatrixGraphOperator_coercive D a hC F k shift hShift))

/-- The graph value map is compact at every real phase. -/
theorem isCompactOperator_formGraphValue_at (k : Phase) : IsCompactOperator (formGraphValue k) := by
  have he : formGraphValue k =
      (formGraphValue 0).comp (formGraphShift k 0).toContinuousLinearMap := by
    ext u : 1
    exact (formGraphValue_shift k 0 u).symm
  rw [he]
  exact isCompactOperator_formGraphValue.comp_clm (formGraphShift k 0).toContinuousLinearMap

theorem matrixResolvent_isCompactOperator {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) {a : ℝ} (ha : 0 < a)
    (hC : ConstantMatrixLower D.constant a) (shift : ℝ) (hShift : a ≤ shift) :
    IsCompactOperator (matrixResolvent D k ha hC shift hShift) :=
  (isCompactOperator_formGraphValue_at k).comp_clm _

theorem retainedMatrixResolvent_isCompactOperator {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (F : Finset Index) (k : Phase) {a : ℝ} (ha : 0 < a)
    (hC : ConstantMatrixLower D.constant a) (shift : ℝ) (hShift : a ≤ shift) :
    IsCompactOperator (retainedMatrixResolvent D F k ha hC shift hShift) :=
  (isCompactOperator_formGraphValue_at k).comp_clm _

end PeriodicAcoustic.Class53

