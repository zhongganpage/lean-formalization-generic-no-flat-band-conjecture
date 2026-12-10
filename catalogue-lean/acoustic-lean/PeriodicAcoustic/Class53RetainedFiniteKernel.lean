import PeriodicAcoustic.Class53RetainedFiniteBlock
import PeriodicAcoustic.Class52FiniteInertia

/-! Exact finite kernel correspondence for a Hermitian retained
comparison above its exterior diagonal cutoff. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

private theorem apply_eq_zero_iff_quadratic_add_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (hA : A.IsSymmetric) (u : H) :
    A u = 0 ↔ ∀ v, (inner ℂ (u+v) (A (u+v))).re = (inner ℂ v (A v)).re := by
  constructor
  · intro hu v
    have hcross : inner ℂ u (A v) = 0 := by
      rw [← hA u v, hu, inner_zero_left]
    rw [map_add, hu, zero_add, inner_add_left, hcross, zero_add]
  · intro h
    have hu : (inner ℂ u (A u)).re = 0 := by
      simpa only [add_zero, map_zero, inner_zero_left, Complex.zero_re] using h 0
    have hcross : (inner ℂ u (A (A u))).re = (inner ℂ (A u) (A u)).re :=
      (congrArg Complex.re (hA u (A u))).symm
    have hdiag := h (A u)
    simp only [map_add, inner_add_right, inner_add_left, Complex.add_re, hu, hcross] at hdiag
    have hn : (inner ℂ (A u) (A u)).re = ‖A u‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    by_contra hne
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith only [hdiag, hn, hpos]

private theorem mulVec_eq_zero_iff_quadratic_add_eq {α : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (hM : M.IsHermitian) (z : α → ℂ) :
    M *ᵥ z = 0 ↔ ∀ y, (star (z+y) ⬝ᵥ M *ᵥ (z+y)).re = (star y ⬝ᵥ M *ᵥ y).re := by
  let T := Matrix.toEuclideanLin M
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hq (x : α → ℂ) :
      (inner ℂ (WithLp.toLp 2 x) (T (WithLp.toLp 2 x))).re = (star x ⬝ᵥ M *ᵥ x).re := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hzero : T (WithLp.toLp 2 z) = 0 ↔ M *ᵥ z = 0 := by
    change WithLp.toLp 2 (M *ᵥ z) = 0 ↔ M *ᵥ z = 0
    constructor
    · intro h
      simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrArg WithLp.ofLp h
    · intro h
      rw [h, WithLp.toLp_zero]
  rw [← hzero, apply_eq_zero_iff_quadratic_add_eq T hT]
  constructor
  · intro h y
    have hy := h (WithLp.toLp 2 y)
    rw [← WithLp.toLp_add, hq, hq] at hy
    exact hy
  · intro h v
    let y := WithLp.ofLp v
    have hy : WithLp.toLp 2 y = v := WithLp.toLp_ofLp 2 v
    have hv := h y
    rw [← hq (z+y), ← hq y, WithLp.toLp_add, hy] at hv
    exact hv

private theorem exteriorMatrixDiagonal_add_supported (C : MaterialMatrix) (F : Finset Index)
    (k : Phase) (E : ℝ) (u v : formGraph k) (hu : u ∈ finiteGraphSupport k F) :
    exteriorMatrixDiagonal C k E F (mFourierCoeff (formGraphValue k (u+v))) =
      exteriorMatrixDiagonal C k E F (mFourierCoeff (formGraphValue k v)) := by
  unfold exteriorMatrixDiagonal
  apply tsum_congr
  intro r
  have hz : mFourierCoeff (formGraphValue k u) r = 0 := hu r r.property
  have ha : mFourierCoeff (formGraphValue k (u+v)) r = mFourierCoeff (formGraphValue k v) r := by
    rw [← coefficientCLM_apply, map_add, map_add, coefficientCLM_apply, coefficientCLM_apply,
      hz, zero_add]
  rw [ha]

/-- The synthesized graph vector solves the shifted retained equation
exactly when its coefficient vector solves the finite lower matrix equation. -/
theorem retainedMatrixGraphOperator_synthesis_eq_zero_iff
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (F : Finset Index) (k : Phase) (E : ℝ) (z : F → ℂ) :
    let M := finiteMatrixSquareMatrix D k E F (fun j => retainedMatrixOutputs (D.factor j) F)
    retainedMatrixGraphOperator D F k (-E) (finiteGraphSynthesis k F z) = 0 ↔ M *ᵥ z = 0 := by
  let A := retainedMatrixGraphOperator D F k (-E)
  let J := finiteGraphSynthesis k F
  let Q := finiteGraphCoefficients k F
  let u := J z
  let O (j : ι) := retainedMatrixOutputs (D.factor j) F
  let M := finiteMatrixSquareMatrix D k E F O
  have hM : M.IsHermitian := finiteMatrixSquareMatrix_isHermitian D k E F O
  have hA : A.toLinearMap.IsSymmetric := (retainedMatrixGraphOperator_isSelfAdjoint D hHerm F k (-E)).isSymmetric
  have hz : Q u = z := finiteGraphCoefficients_synthesis k F z
  change A u = 0 ↔ M *ᵥ z = 0
  constructor
  · intro hu
    have hG := (apply_eq_zero_iff_quadratic_add_eq A.toLinearMap hA u).mp hu
    apply (mulVec_eq_zero_iff_quadratic_add_eq M hM z).mpr
    intro y
    calc
      (star (z+y) ⬝ᵥ M *ᵥ (z+y)).re =
          (inner ℂ (J (z+y)) (A (J (z+y)))).re :=
        (retainedMatrixGraphOperator_quadratic_synthesis D F k E (z+y)).symm
      _ = (inner ℂ (J y) (A (J y))).re := by rw [J.map_add]; exact hG (J y)
      _ = (star y ⬝ᵥ M *ᵥ y).re := retainedMatrixGraphOperator_quadratic_synthesis D F k E y
  · intro hzero
    apply (apply_eq_zero_iff_quadratic_add_eq A.toLinearMap hA u).mpr
    intro v
    have hF := (mulVec_eq_zero_iff_quadratic_add_eq M hM z).mp hzero (Q v)
    have hExt := exteriorMatrixDiagonal_add_supported D.constant F k E u v
      (finiteGraphSynthesis_mem k F z)
    have h1 := retainedMatrixGraphOperator_quadratic_split D F k E (u+v)
    have h2 := retainedMatrixGraphOperator_quadratic_split D F k E v
    change (inner ℂ (u+v) (A (u+v))).re =
      (star (Q (u+v)) ⬝ᵥ M *ᵥ Q (u+v)).re +
        exteriorMatrixDiagonal D.constant k E F (mFourierCoeff (formGraphValue k (u+v))) at h1
    rw [Q.map_add, hz, hF, hExt] at h1
    exact h1.trans h2.symm

/-- Every graph kernel vector comes from the exact finite kernel under
the strict exterior diagonal hypothesis. -/
theorem retainedMatrixGraphOperator_eq_zero_iff_exists_finite_kernel
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (F : Finset Index) (k : Phase) (E : ℝ)
    (hDiag : ∀ r ∉ F, E < constantMatrixDiagonal D.constant k r) (u : formGraph k) :
    let M := finiteMatrixSquareMatrix D k E F (fun j => retainedMatrixOutputs (D.factor j) F)
    retainedMatrixGraphOperator D F k (-E) u = 0 ↔
      ∃ z : F → ℂ, finiteGraphSynthesis k F z = u ∧ M *ᵥ z = 0 := by
  constructor
  · intro hu
    have hSupp : u ∈ finiteGraphSupport k F :=
      retainedMatrixGraphOperator_supported_of_exterior_lt D F k E u hu hDiag
    have hEq := finiteGraphSynthesis_coefficients_of_mem k F u hSupp
    refine ⟨finiteGraphCoefficients k F u, hEq, ?_⟩
    exact (retainedMatrixGraphOperator_synthesis_eq_zero_iff D hHerm F k E _).mp (hEq.symm ▸ hu)
  · rintro ⟨z, rfl, hz⟩
    exact (retainedMatrixGraphOperator_synthesis_eq_zero_iff D hHerm F k E z).mpr hz


/-- Triviality of the physical retained kernel rules out a zero
eigenvalue of the exact finite lower matrix. -/
theorem finite_lower_eigenvalues_ne_zero_of_retained_kernel_zero
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (F : Finset Index) (k : Phase) (E : ℝ)
    (hKernel : ∀ u : formGraph k, retainedMatrixGraphOperator D F k (-E) u = 0 → u = 0) :
    let hM := finiteMatrixSquareMatrix_isHermitian D k E F
      (fun j => retainedMatrixOutputs (D.factor j) F)
    ∀ i, hM.eigenvalues i ≠ 0 := by
  let O (j : ι) := retainedMatrixOutputs (D.factor j) F
  let M := finiteMatrixSquareMatrix D k E F O
  let hM := finiteMatrixSquareMatrix_isHermitian D k E F O
  change ∀ i, hM.eigenvalues i ≠ 0
  intro i hi
  let z := (hM.eigenvectorBasis i).ofLp
  have hz : M *ᵥ z = 0 := by
    simpa only [z, hi, zero_smul] using hM.mulVec_eigenvectorBasis i
  have hu := hKernel _ ((retainedMatrixGraphOperator_synthesis_eq_zero_iff D hHerm F k E z).mpr hz)
  have hCoeff := congrArg (finiteGraphCoefficients k F) hu
  rw [finiteGraphCoefficients_synthesis, map_zero] at hCoeff
  apply hM.eigenvectorBasis.orthonormal.ne_zero i
  change WithLp.toLp 2 z = 0
  rw [hCoeff, WithLp.toLp_zero]

end PeriodicAcoustic.Class53

