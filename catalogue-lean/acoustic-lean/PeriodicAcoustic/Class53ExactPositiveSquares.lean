import PeriodicAcoustic.Class53PositiveFourierFactorization

/-! The finite positive-square representation of a uniformly positive
Hermitian Fourier field, with the constant reserve of Class 53. -/

noncomputable section

open UnitAddTorus Matrix
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

/-- Every finite Hermitian Fourier field with spectral floor 4a has an
exact finite positive-square representation whose constant exceeds aI. -/
theorem exists_exact_positiveSquares_of_spectral_floor (A : MatrixStencil) {a : ℝ}
    (ha : 0 < a) (hA : ∀ x, (matrixStencilValue A x).IsHermitian)
    (hFloor : ∀ x i, 4*a ≤ (hA x).eigenvalues i) :
    ∃ (S : Finset Index) (D : WeightedMatrixSquares (Option S)),
      (D.constant-a • (1 : MaterialMatrix)).PosDef ∧
        ∀ x, D.field x = matrixStencilValue A x := by
  let L : MatrixStencil := A++[(0,-((2*a) • (1 : MaterialMatrix)))]
  have hLvalue (x : Cell) :
      matrixStencilValue L x = matrixStencilValue A x-(2*a) • (1 : MaterialMatrix) := by
    change matrixStencilValue (A++_) x = _
    simp only [matrixStencilValue_append, matrixStencilValue_cons, matrixStencilValue_nil,
      mFourier_zero, ContinuousMap.one_apply, one_smul, add_zero, sub_eq_add_neg]
  have hL (x : Cell) : (matrixStencilValue L x).IsHermitian := by
    rw [hLvalue]
    exact (hA x).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (2*a)))
  have hLow (x : Cell) (i : Fin 3) : 2*a ≤ (hL x).eigenvalues i := by
    let μ := (hL x).eigenvalues i
    have hμ : μ ∈ spectrum ℝ (matrixStencilValue L x) := (hL x).eigenvalues_mem_spectrum_real i
    have hShift : μ+2*a ∈ spectrum ℝ (matrixStencilValue A x) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, add_smul]
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hLvalue] at hμ
      convert hμ using 2
      abel
    rw [(hA x).spectrum_real_eq_range_eigenvalues] at hShift
    obtain ⟨j,hj⟩ := hShift
    change 2*a ≤ μ
    linarith only [hFloor x j, hj]
  obtain ⟨M,hM⟩ := (isCompact_univ.image (matrixStencilValue_continuous L).norm).bddAbove
  have hHigh (x : Cell) (i : Fin 3) : (hL x).eigenvalues i ≤ max M (2*a) := by
    calc
      (hL x).eigenvalues i ≤ ‖(hL x).eigenvalues i‖ := Real.le_norm_self _
      _ ≤ ‖matrixStencilValue L x‖ :=
        spectrum.norm_le_norm_of_mem ((hL x).eigenvalues_mem_spectrum_real i)
      _ ≤ M := hM ⟨x, Set.mem_univ x, rfl⟩
      _ ≤ max M (2*a) := le_max_left _ _
  obtain ⟨S,D,hDconst,hDfield⟩ := exists_positiveFourierSquare_factorization L ha
    (show 0 < 2*a by positivity) (le_max_right M (2*a)) hL hLow hHigh
  refine ⟨S,D,hDconst,fun x => ?_⟩
  rw [hDfield,hLvalue]
  abel

end PeriodicAcoustic.Class53
