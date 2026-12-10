import PeriodicAcoustic.Class52FiniteForms
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! The finite upper and lower comparisons are literal Hermitian matrices
whose Gram contributions are the differentiated stencil rows. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Class52

/-- The linear map taking a finite trial vector to a differentiated stencil row. -/
def finiteStencilRowLinear (L : List (Index × ℂ)) (F : Finset Index) (l : Index) :
    (F → ℂ) →ₗ[ℂ] ℂ :=
  (L.map fun p => if hp : l-p.1 ∈ F then
    (p.2*((l-p.1) 0 : ℂ)) • LinearMap.proj (⟨l-p.1,hp⟩ : F) else 0).sum

theorem finiteStencilRowLinear_apply (L : List (Index × ℂ)) (F : Finset Index)
    (l : Index) (z : F → ℂ) :
    finiteStencilRowLinear L F l z = finiteStencilRow L F l z := by
  induction L with
  | nil => simp [finiteStencilRowLinear,finiteStencilRow]
  | cons p L ih =>
    simp only [finiteStencilRowLinear,List.map_cons,List.sum_cons,LinearMap.add_apply,
      finiteStencilRow] at *
    rw [ih]
    by_cases hp : l-p.1 ∈ F
    · simp [hp,extendCoefficients,mul_assoc]
    · simp [hp,extendCoefficients]

/-- One matrix column amplitude at a stencil output. -/
def finiteStencilEntry (L : List (Index × ℂ)) (F : Finset Index) (l : Index) (r : F) : ℂ :=
  finiteStencilRowLinear L F l (Pi.single r 1)

theorem sum_mul_finiteStencilEntry (L : List (Index × ℂ)) (F : Finset Index)
    (l : Index) (z : F → ℂ) :
    (∑ r : F, z r * finiteStencilEntry L F l r) = finiteStencilRow L F l z := by
  rw [← finiteStencilRowLinear_apply]
  simp only [finiteStencilEntry, ← smul_eq_mul (z _) ((_ : ℂ)),← map_smul,← map_sum]
  congr 1
  ext r
  simp [Pi.single_apply]

/-- The normalized comparison matrix shifted by the energy endpoint.
Using all reached rows produces the upper matrix. Using only wholly
retained rows produces the lower matrix. -/
def finiteStencilMatrix (γ₁ γ₂ e : ℝ) (F : Finset Index) (O : Fin 5 → Finset Index) :
    Matrix F F ℂ :=
  Matrix.diagonal (fun r : F => ((physicalStencilDiagonal γ₁ γ₂ r-e : ℝ) : ℂ)) +
    ∑ j : Fin 5, ∑ l ∈ O j, (((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) •
      Matrix.gram ℂ (finiteStencilEntry (squareStencil j) F l)

theorem finiteStencilMatrix_isHermitian (γ₁ γ₂ e : ℝ) (F : Finset Index)
    (O : Fin 5 → Finset Index) :
    (finiteStencilMatrix γ₁ γ₂ e F O).IsHermitian := by
  unfold finiteStencilMatrix
  apply IsHermitian.add
  · apply isHermitian_diagonal_iff.mpr
    intro i
    exact Complex.conj_ofReal _
  · apply isSelfAdjoint_sum
    intro j _
    apply isSelfAdjoint_sum
    intro l _
    exact (Matrix.isHermitian_gram ℂ _).smul (Complex.conj_ofReal _)

/-- The matrix realizes the real normalized shifted comparison form. -/
theorem finiteStencilMatrix_quadratic (γ₁ γ₂ e : ℝ) (F : Finset Index)
    (O : Fin 5 → Finset Index) (z : F → ℂ) :
    (star z ⬝ᵥ finiteStencilMatrix γ₁ γ₂ e F O *ᵥ z).re =
      finiteStencilForm γ₁ γ₂ e F O z := by
  have hD :
      (star z ⬝ᵥ Matrix.diagonal (fun r : F =>
        ((physicalStencilDiagonal γ₁ γ₂ r-e : ℝ) : ℂ)) *ᵥ z).re =
        ∑ r : F, (physicalStencilDiagonal γ₁ γ₂ r-e)*‖z r‖^2 := by
    simp only [dotProduct,Complex.re_sum,Pi.star_apply,Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_left_comm]
    change (((physicalStencilDiagonal γ₁ γ₂ r-e : ℝ) : ℂ) * (conj (z r)*z r)).re = _
    rw [mul_comm (conj (z r)),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hG (j : Fin 5) (l : Index) :
      (star z ⬝ᵥ ((((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) •
        Matrix.gram ℂ (finiteStencilEntry (squareStencil j) F l)) *ᵥ z).re =
        ((squareWeightNumerator j : ℝ)/50)*‖finiteStencilRow (squareStencil j) F l z‖^2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.star_dotProduct_gram_mulVec]
    simp only [smul_eq_mul, sum_mul_finiteStencilEntry, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner]
  unfold finiteStencilMatrix finiteStencilForm
  simp only [Matrix.add_mulVec,dotProduct_add,Complex.add_re,Matrix.sum_mulVec,
    dotProduct_sum,Complex.re_sum]
  exact congrArg₂ (·+·) hD (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl (fun l _ => hG j l))

end PeriodicAcoustic.Class52
