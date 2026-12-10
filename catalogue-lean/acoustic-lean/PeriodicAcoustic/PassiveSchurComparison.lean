import Mathlib.Analysis.Matrix.PosDef

/-! Pointwise Schur comparison for the active and passive principal
blocks. The estimates apply to finite-dimensional vectors at a point. -/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

namespace PeriodicAcoustic

variable {r p : Type*} [Fintype r] [Fintype p] [DecidableEq r]

/-- The passive Schur complement of the principal tensor whose lower
mixed block is `B`. -/
def passiveSchurComplement (A₀ : Matrix r r ℝ) (B : Matrix p r ℝ)
    (G : Matrix p p ℝ) : Matrix p p ℝ := G - B * A₀⁻¹ * Bᵀ

/-- Exact real completion of the square for the active/passive block. -/
theorem realSchur_quadratic_complete_square (A₀ : Matrix r r ℝ) (B : Matrix p r ℝ)
    (G : Matrix p p ℝ) (hA₀ : A₀.PosDef) (x : r → ℝ) (y : p → ℝ) :
    (x ⊕ᵥ y) ⬝ᵥ ((Matrix.fromBlocks A₀ Bᵀ B G) *ᵥ (x ⊕ᵥ y)) =
      (x + (A₀⁻¹ * Bᵀ) *ᵥ y) ⬝ᵥ (A₀ *ᵥ (x + (A₀⁻¹ * Bᵀ) *ᵥ y)) +
        y ⬝ᵥ ((passiveSchurComplement A₀ B G) *ᵥ y) := by
  let := hA₀.isUnit.invertible
  simpa only [passiveSchurComplement, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, star_trivial, Matrix.dotProduct_mulVec] using
    Matrix.schur_complement_eq₁₁ Bᵀ G x y hA₀.1

/-- Dropping the nonnegative completed square bounds the real full
quadratic by the passive Schur form. -/
theorem realSchur_quadratic_lower (A₀ : Matrix r r ℝ) (B : Matrix p r ℝ)
    (G : Matrix p p ℝ) (hA₀ : A₀.PosDef) (x : r → ℝ) (y : p → ℝ) :
    y ⬝ᵥ ((passiveSchurComplement A₀ B G) *ᵥ y) ≤
      (x ⊕ᵥ y) ⬝ᵥ ((Matrix.fromBlocks A₀ Bᵀ B G) *ᵥ (x ⊕ᵥ y)) := by
  rw [realSchur_quadratic_complete_square A₀ B G hA₀ x y]
  exact le_add_of_nonneg_left (by
    simpa only [star_trivial] using
      hA₀.posSemidef.dotProduct_mulVec_nonneg (x + (A₀⁻¹ * Bᵀ) *ᵥ y))

/-- A full-matrix ellipticity floor passes to the passive Schur
complement with the same constant. -/
theorem passiveSchurComplement_floor (A₀ : Matrix r r ℝ) (B : Matrix p r ℝ)
    (G : Matrix p p ℝ) (hA₀ : A₀.PosDef) {a : ℝ} (ha : 0 ≤ a)
    (hell : ∀ z : r ⊕ p → ℝ, a * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((Matrix.fromBlocks A₀ Bᵀ B G) *ᵥ z))
    (y : p → ℝ) :
    a * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((passiveSchurComplement A₀ B G) *ᵥ y) := by
  let x := -((A₀⁻¹ * Bᵀ) *ᵥ y)
  have hy := hell (x ⊕ᵥ y)
  rw [realSchur_quadratic_complete_square A₀ B G hA₀,
    show x + (A₀⁻¹ * Bᵀ) *ᵥ y = 0 from neg_add_cancel _,
    zero_dotProduct,zero_add,sumElim_dotProduct_sumElim,mul_add] at hy
  have hx : 0 ≤ x ⬝ᵥ x := by
    unfold dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact (le_add_of_nonneg_left (mul_nonneg ha hx)).trans hy

/-- The real part of the complex quadratic form of a real matrix. -/
def realMatrixComplexQuadratic {n : Type*} [Fintype n] (M : Matrix n n ℝ) (z : n → ℂ) : ℝ :=
  ((star z) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z)).re

theorem realMatrixComplexQuadratic_split {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (z : n → ℂ) :
    realMatrixComplexQuadratic M z =
      (fun i => (z i).re) ⬝ᵥ (M *ᵥ fun i => (z i).re) +
        (fun i => (z i).im) ⬝ᵥ (M *ᵥ fun i => (z i).im) := by
  have hterm (i j : n) :
      (((star z) i) * ((M i j : ℂ) * z j)).re =
        (z i).re * (M i j * (z j).re) + (z i).im * (M i j * (z j).im) := by
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      zero_mul,sub_zero,add_zero]
    ring
  simp only [realMatrixComplexQuadratic,dotProduct,Matrix.mulVec,Finset.mul_sum,
    Matrix.map_apply,Complex.re_sum,hterm,Finset.sum_add_distrib]

/-- Pointwise passive comparison for complex Bloch gradient components. -/
theorem complexSchur_quadratic_lower (A₀ : Matrix r r ℝ) (B : Matrix p r ℝ)
    (G : Matrix p p ℝ) (hA₀ : A₀.PosDef) (x : r → ℂ) (y : p → ℂ) :
    realMatrixComplexQuadratic (passiveSchurComplement A₀ B G) y ≤
      realMatrixComplexQuadratic (Matrix.fromBlocks A₀ Bᵀ B G) (x ⊕ᵥ y) := by
  rw [realMatrixComplexQuadratic_split,realMatrixComplexQuadratic_split]
  have hre : (fun i => ((x ⊕ᵥ y) i).re) = Sum.elim (fun i => (x i).re) (fun i => (y i).re) := by
    funext i
    cases i <;> rfl
  have him : (fun i => ((x ⊕ᵥ y) i).im) = Sum.elim (fun i => (x i).im) (fun i => (y i).im) := by
    funext i
    cases i <;> rfl
  rw [hre,him]
  exact add_le_add
    (realSchur_quadratic_lower A₀ B G hA₀ (fun i => (x i).re) (fun i => (y i).re))
    (realSchur_quadratic_lower A₀ B G hA₀ (fun i => (x i).im) (fun i => (y i).im))

omit [DecidableEq r] in
/-- The active principal block is positive definite when the full real
matrix has a strictly positive common floor. -/
theorem activeBlock_posDef_of_full_floor (A₀ : Matrix r r ℝ) (B : Matrix p r ℝ)
    (G : Matrix p p ℝ) (hsym : A₀.IsSymm) {a : ℝ} (ha : 0 < a)
    (hell : ∀ z : r ⊕ p → ℝ, a * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((Matrix.fromBlocks A₀ Bᵀ B G) *ᵥ z)) :
    A₀.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym) ?_
  intro x hx
  have hnonneg : 0 ≤ x ⬝ᵥ x := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hxx : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne hnonneg (fun h => hx (dotProduct_self_eq_zero.mp h.symm))
  have hf := hell (x ⊕ᵥ (0 : p → ℝ))
  classical
  simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.mulVec_zero, add_zero, sumElim_dotProduct_sumElim, zero_dotProduct] at hf
  simpa only [star_trivial] using (mul_pos ha hxx).trans_le hf

omit [Fintype p] in
/-- Symmetry of the passive principal block passes through the Schur
subtraction. -/
theorem passiveSchurComplement_isSymm (A₀ : Matrix r r ℝ) (B : Matrix p r ℝ)
    (G : Matrix p p ℝ) (hA₀ : A₀.PosDef) (hG : G.IsSymm) :
    (passiveSchurComplement A₀ B G).IsSymm := by
  have hs : (B * A₀⁻¹ * Bᵀ).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose B hA₀.1.inv
  exact Matrix.isHermitian_iff_isSymm.mp
    ((Matrix.isHermitian_iff_isSymm.mpr hG).sub hs)

/-- A real passive floor controls complex components as well. -/
theorem complexSchur_quadratic_floor (A₀ : Matrix r r ℝ) (B : Matrix p r ℝ)
    (G : Matrix p p ℝ) (hA₀ : A₀.PosDef) {a : ℝ} (ha : 0 ≤ a)
    (hell : ∀ z : r ⊕ p → ℝ, a * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((Matrix.fromBlocks A₀ Bᵀ B G) *ᵥ z))
    (x : r → ℂ) (y : p → ℂ) :
    a * ∑ i, ‖y i‖^2 ≤ realMatrixComplexQuadratic (Matrix.fromBlocks A₀ Bᵀ B G) (x ⊕ᵥ y) := by
  refine le_trans ?_ (complexSchur_quadratic_lower A₀ B G hA₀ x y)
  rw [realMatrixComplexQuadratic_split]
  have hr := passiveSchurComplement_floor A₀ B G hA₀ ha hell (fun i => (y i).re)
  have hi := passiveSchurComplement_floor A₀ B G hA₀ ha hell (fun i => (y i).im)
  have hnorm (z : ℂ) : ‖z‖^2 = z.re*z.re + z.im*z.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  simpa only [dotProduct,hnorm,Finset.sum_add_distrib,mul_add] using add_le_add hr hi


end PeriodicAcoustic
