import PeriodicAcoustic.Class53ExactPositiveSquares
import PeriodicAcoustic.TrigTensor

/-! The exact positive-square construction for the real symmetric
trigonometric tensors and their physical ellipticity bound. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace PeriodicAcoustic.Class53

private def trigTensorFrequencyPair (A : TrigTensor) (g : Index) : MatrixStencil :=
  [(g, Matrix.of (A.amplitude g)), (-g, Matrix.of (fun i j => conj (A.amplitude g i j)))]

/-- The literal real tensor as a finite complex matrix stencil. Each stored
positive/negative pair remains distinct until coefficients are collected. -/
def trigTensorMatrixStencil (A : TrigTensor) : MatrixStencil :=
  (0, Matrix.of (fun i j => (A.background i j : ℂ))) ::
    A.frequencies.toList.flatMap (trigTensorFrequencyPair A)

private theorem matrixStencilValue_flatMap {ι : Type*} (f : ι → MatrixStencil)
    (s : List ι) (x : Cell) :
    matrixStencilValue (s.flatMap f) x = (s.map (fun g => matrixStencilValue (f g) x)).sum := by
  induction s with
  | nil => simp [matrixStencilValue_nil]
  | cons g s ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, matrixStencilValue_append, ih]

theorem trigTensorMatrixStencil_value (A : TrigTensor) (x : Cell) :
    matrixStencilValue (trigTensorMatrixStencil A) x =
      Matrix.of (fun i j => (A.field x i j : ℂ)) := by
  rw [trigTensorMatrixStencil, matrixStencilValue_cons, mFourier_zero, ContinuousMap.one_apply,
    one_smul, matrixStencilValue_flatMap, Finset.sum_map_toList]
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.sum_apply]
  rw [show (A.field x i j : ℂ) = (A.background i j : ℂ) +
      ∑ g ∈ A.frequencies,
        (A.amplitude g i j * mFourier g x + conj (A.amplitude g i j) * mFourier (-g) x) by
    simpa [mFourier_zero] using A.field_mul_mode i j 0 x]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [trigTensorFrequencyPair, matrixStencilValue_cons, matrixStencilValue_nil, add_zero,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [mul_comm (mFourier g x), mul_comm (mFourier (-g) x)]

private theorem realTensorMatrix_isHermitian (A : TrigTensor) (x : Cell) :
    (Matrix.of (fun i j => (A.field x i j : ℂ))).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
  rw [A.field_symmetric x i j]

private theorem realTensorMatrix_eigenvalue_floor (A : TrigTensor) {b : ℝ}
    (hA : RealElliptic A.field b) (x : Cell) (i : Fin 3) :
    b ≤ (realTensorMatrix_isHermitian A x).eigenvalues i := by
  let C : MaterialMatrix := Matrix.of (fun r s => (A.field x r s : ℂ))
  let hC : C.IsHermitian := realTensorMatrix_isHermitian A x
  let v : Fin 3 → ℂ := ⇑(hC.eigenvectorBasis i)
  have hPair : pairing A.field x v v = star v ⬝ᵥ (C *ᵥ v) := by
    simp only [pairing, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, Complex.star_def,
      RCLike.inner_apply', C, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hNorm : (star v ⬝ᵥ v).re = ∑ j, ‖v j‖^2 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hUnit : ∑ j, ‖v j‖^2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq (hC.eigenvectorBasis i), hC.eigenvectorBasis.norm_eq_one, one_pow]
  have hBound := pairing_floor hA x v
  rw [hPair, hC.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.smul_re, hNorm, hUnit,
    mul_one, smul_eq_mul, mul_one] at hBound
  exact hBound

/-- The original real tensor occurs as the exact weighted square field, with
the source's constant reserve controlled by physical ellipticity. -/
theorem exists_exact_positiveSquares_of_realTensor (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A.field (4*a)) :
    ∃ (S : Finset Index) (D : WeightedMatrixSquares (Option S)),
      (D.constant-a • (1 : MaterialMatrix)).PosDef ∧
        ∀ x, D.field x = Matrix.of (fun i j => (A.field x i j : ℂ)) := by
  have hHerm (x : Cell) : (matrixStencilValue (trigTensorMatrixStencil A) x).IsHermitian := by
    rw [trigTensorMatrixStencil_value]
    exact realTensorMatrix_isHermitian A x
  have hLow (x : Cell) (i : Fin 3) : 4*a ≤ (hHerm x).eigenvalues i := by
    have transfer (C : MaterialMatrix) (hC : C = Matrix.of (fun i j => (A.field x i j : ℂ)))
        (hCHerm : C.IsHermitian) : 4*a ≤ hCHerm.eigenvalues i := by
      subst C
      exact realTensorMatrix_eigenvalue_floor A hA x i
    exact transfer _ (trigTensorMatrixStencil_value A x) (hHerm x)
  obtain ⟨S,D,hDconst,hDfield⟩ :=
    exists_exact_positiveSquares_of_spectral_floor (trigTensorMatrixStencil A) ha hHerm hLow
  exact ⟨S,D,hDconst,fun x => (hDfield x).trans (trigTensorMatrixStencil_value A x)⟩

end PeriodicAcoustic.Class53
