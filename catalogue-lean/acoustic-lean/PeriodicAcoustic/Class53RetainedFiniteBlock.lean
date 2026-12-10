import PeriodicAcoustic.Class53RetainedExterior
import PeriodicAcoustic.Class53FiniteMatrices
import PeriodicAcoustic.RationalSchurMatrices

/-! The exact finite retained block and the whole exterior diagonal,
represented in the physical graph coordinates. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Matrix InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- The coordinate restriction to the finite set of Fourier labels. -/
def finiteGraphCoefficients (k : Phase) (F : Finset Index) : formGraph k →ₗ[ℂ] (F → ℂ) :=
  LinearMap.pi fun r : F => (coefficientCLM r).toLinearMap.comp (formGraphValue k).toLinearMap

@[simp] theorem finiteGraphCoefficients_apply (k : Phase) (F : Finset Index)
    (u : formGraph k) (r : F) :
    finiteGraphCoefficients k F u r = mFourierCoeff (formGraphValue k u) r :=
  coefficientCLM_apply r _

/-- Synthesize a graph vector from the finite coefficients at the actual
real phase. -/
def finiteGraphSynthesis (k : Phase) (F : Finset Index) : (F → ℂ) →ₗ[ℂ] formGraph k where
  toFun z := formGraphShift 0 k (PeriodicAcoustic.finiteGraphSynthesis F z)
  map_add' z w := by
    rw [← map_add (formGraphShift 0 k)]
    congr 1
    simp only [PeriodicAcoustic.finiteGraphSynthesis, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul (formGraphShift 0 k)]
    congr 1
    simp only [PeriodicAcoustic.finiteGraphSynthesis, Pi.smul_apply, smul_eq_mul,
      Finset.smul_sum, mul_smul]

theorem finiteGraphSynthesis_coeff (k : Phase) (F : Finset Index) (z : F → ℂ) (r : Index) :
    mFourierCoeff (formGraphValue k (finiteGraphSynthesis k F z)) r =
      Class52.extendCoefficients F z r := by
  change mFourierCoeff (formGraphValue k (formGraphShift 0 k
    (PeriodicAcoustic.finiteGraphSynthesis F z))) r = _
  rw [formGraphValue_shift, PeriodicAcoustic.finiteGraphSynthesis_coeff]
  rfl
/-- The synthesis and restriction are inverse on the finite coordinates. -/
theorem finiteGraphCoefficients_synthesis (k : Phase) (F : Finset Index) (z : F → ℂ) :
    finiteGraphCoefficients k F (finiteGraphSynthesis k F z) = z := by
  funext r
  rw [finiteGraphCoefficients_apply, finiteGraphSynthesis_coeff, Class52.extendCoefficients,
    dite_eq_left r.property]

/-- The graph subspace supported on the finite set. -/
def finiteGraphSupport (k : Phase) (F : Finset Index) : Submodule ℂ (formGraph k) where
  carrier := {u | ∀ r ∉ F, mFourierCoeff (formGraphValue k u) r = 0}
  zero_mem' := by
    intro r _
    rw [map_zero, ← coefficientCLM_apply, map_zero]
  add_mem' {u v} hu hv := by
    intro r hr
    rw [← coefficientCLM_apply, map_add, map_add, coefficientCLM_apply,
      coefficientCLM_apply, hu r hr, hv r hr, add_zero]
  smul_mem' c u hu := by
    intro r hr
    rw [← coefficientCLM_apply, map_smul, map_smul, coefficientCLM_apply, hu r hr, smul_zero]

theorem finiteGraphSynthesis_mem (k : Phase) (F : Finset Index) (z : F → ℂ) :
    finiteGraphSynthesis k F z ∈ finiteGraphSupport k F := by
  intro r hr
  rw [finiteGraphSynthesis_coeff, Class52.extendCoefficients, dite_eq_right hr]

theorem finiteGraphSynthesis_coefficients_of_mem (k : Phase) (F : Finset Index)
    (u : formGraph k) (hu : u ∈ finiteGraphSupport k F) :
    finiteGraphSynthesis k F (finiteGraphCoefficients k F u) = u := by
  let v := formGraphShift k 0 u
  have hv : FourierGraphSupported F v := by
    intro r hr
    change mFourierCoeff (formGraphValue 0 (formGraphShift k 0 u)) r = 0
    rw [formGraphValue_shift]
    exact hu r hr
  have hc : finiteGraphCoefficients k F u = finiteFourierCoefficients F v := by
    funext r
    rw [finiteGraphCoefficients_apply]
    change _ = mFourierCoeff (formGraphValue 0 (formGraphShift k 0 u)) r
    rw [formGraphValue_shift]
  change formGraphShift 0 k (PeriodicAcoustic.finiteGraphSynthesis F (finiteGraphCoefficients k F u)) = u
  rw [hc, PeriodicAcoustic.finiteGraphSynthesis_coefficients F hv]
  exact (formGraphShift k 0).symm_apply_apply u
/-- The finite coefficient space is linearly equivalent to the supported
physical graph. -/
def finiteGraphSupportEquiv (k : Phase) (F : Finset Index) :
    (F → ℂ) ≃ₗ[ℂ] finiteGraphSupport k F where
  toFun z := ⟨finiteGraphSynthesis k F z, finiteGraphSynthesis_mem k F z⟩
  invFun u := finiteGraphCoefficients k F u
  left_inv z := finiteGraphCoefficients_synthesis k F z
  right_inv u := Subtype.ext (finiteGraphSynthesis_coefficients_of_mem k F u u.property)
  map_add' z w := Subtype.ext ((finiteGraphSynthesis k F).map_add z w)
  map_smul' c z := Subtype.ext ((finiteGraphSynthesis k F).map_smul c z)

/-- The physical retained shifted form splits exactly into the assembled
finite Hermitian form and the shifted constant diagonal at all exterior labels. -/
theorem retainedMatrixGraphOperator_quadratic_split {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (F : Finset Index) (k : Phase) (E : ℝ) (u : formGraph k) :
    let O (j : ι) := retainedMatrixOutputs (D.factor j) F
    let z := finiteGraphCoefficients k F u
    (inner ℂ u (retainedMatrixGraphOperator D F k (-E) u)).re =
      (star z ⬝ᵥ finiteMatrixSquareMatrix D k E F O *ᵥ z).re +
        exteriorMatrixDiagonal D.constant k E F (mFourierCoeff (formGraphValue k u)) := by
  let U := formGraphEquiv k u
  let c := mFourierCoeff (formGraphValue k u)
  let O (j : ι) := retainedMatrixOutputs (D.factor j) F
  let z := finiteGraphCoefficients k F u
  have hzc : z = (fun r : F => c r) := funext (finiteGraphCoefficients_apply k F u)
  have hs : HasSum (fun r : Index => (constantMatrixDiagonal D.constant k r-E) * ‖c r‖^2)
      (constantMatrixEnergy D.constant U-E*‖formGraphValue k u‖^2) := by
    apply ((constantMatrixDiagonal_hasSum D.constant U).sub
      ((Class49.Transverse.sq_sum (formGraphValue k u)).mul_left E)).congr_fun
    intro r
    change (constantMatrixDiagonal D.constant k r-E)*‖c r‖^2 =
      constantMatrixDiagonal D.constant k r*‖c r‖^2-E*‖c r‖^2
    ring
  have hsplit : constantMatrixEnergy D.constant U-E*‖formGraphValue k u‖^2 =
      (∑ r : F, (constantMatrixDiagonal D.constant k r-E)*‖z r‖^2) +
        exteriorMatrixDiagonal D.constant k E F c := by
    rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_compl (s := F), hzc]
    rw [Finset.sum_coe_sort F (fun r : Index => (constantMatrixDiagonal D.constant k r-E)*‖c r‖^2)]
    rfl
  have hSq : (∑ j, ∑ l ∈ O j, D.weight j *
      ∑ i, ‖matrixStencilRow (D.factor j) k c l i‖^2) =
      ∑ j, ∑ l ∈ O j, D.weight j * ∑ i, ‖finiteMatrixStencilRow (D.factor j) k F z l i‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l hl
    have hRet := ((mem_retainedMatrixOutputs_iff (D.factor j) F l).mp hl).2
    simp_rw [hzc, finiteMatrixStencilRow_eq_of_retained _ _ _ _ _ _ hRet]
  change (inner ℂ u (retainedMatrixGraphOperator D F k (-E) u)).re = _
  rw [retainedMatrixGraphOperator_quadratic, finiteMatrixSquareMatrix_quadratic,
    retainedMatrixEnergy, finiteMatrixSquareForm]
  change constantMatrixEnergy D.constant U + (∑ j, ∑ l ∈ O j,
      D.weight j * ∑ i, ‖matrixStencilRow (D.factor j) k c l i‖^2) + -E*‖formGraphValue k u‖^2 =
    ((∑ r : F, (constantMatrixDiagonal D.constant k r-E)*‖z r‖^2) +
      (∑ j, ∑ l ∈ O j, D.weight j * ∑ i, ‖finiteMatrixStencilRow (D.factor j) k F z l i‖^2)) +
    exteriorMatrixDiagonal D.constant k E F c
  rw [hSq]
  linarith only [hsplit]

/-- On the synthesized finite vectors the exterior part is zero, so the
graph shifted form is exactly the finite lower-matrix quadratic form. -/
theorem retainedMatrixGraphOperator_quadratic_synthesis {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (F : Finset Index) (k : Phase) (E : ℝ) (z : F → ℂ) :
    let A := finiteMatrixSquareMatrix D k E F (fun j => retainedMatrixOutputs (D.factor j) F)
    let u := finiteGraphSynthesis k F z
    (inner ℂ u (retainedMatrixGraphOperator D F k (-E) u)).re = (star z ⬝ᵥ A *ᵥ z).re := by
  let u := finiteGraphSynthesis k F z
  have h := retainedMatrixGraphOperator_quadratic_split D F k E u
  dsimp only at h
  rw [finiteGraphCoefficients_synthesis] at h
  have hExt : exteriorMatrixDiagonal D.constant k E F (mFourierCoeff (formGraphValue k u)) = 0 := by
    unfold exteriorMatrixDiagonal
    have hz (r : ↑(F : Set Index)ᶜ) :
        mFourierCoeff (formGraphValue k u) r = 0 := finiteGraphSynthesis_mem k F z r r.property
    simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, tsum_zero]
  rw [hExt, add_zero] at h
  exact h

/-- Above the strict exterior cutoff, restricting a strictly negative
retained graph vector to its finite coefficients keeps it strictly negative. -/
theorem finite_lower_quadratic_neg_of_retained_neg {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (F : Finset Index) (k : Phase) (E : ℝ)
    (hDiag : ∀ r ∉ F, E < constantMatrixDiagonal D.constant k r)
    (u : formGraph k) (hu : (inner ℂ u (retainedMatrixGraphOperator D F k (-E) u)).re < 0) :
    let A := finiteMatrixSquareMatrix D k E F (fun j => retainedMatrixOutputs (D.factor j) F)
    let z := finiteGraphCoefficients k F u
    (star z ⬝ᵥ A *ᵥ z).re < 0 := by
  have hExt : 0 ≤ exteriorMatrixDiagonal D.constant k E F
      (mFourierCoeff (formGraphValue k u)) := by
    apply tsum_nonneg
    intro r
    exact mul_nonneg (sub_nonneg.mpr (hDiag r r.property).le) (sq_nonneg _)
  rw [retainedMatrixGraphOperator_quadratic_split] at hu
  dsimp only at hu ⊢
  linarith only [hExt, hu]

end PeriodicAcoustic.Class53

