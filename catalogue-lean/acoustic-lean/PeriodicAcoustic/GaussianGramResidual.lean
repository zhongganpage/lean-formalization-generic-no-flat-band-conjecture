import PeriodicAcoustic.GramResidual
import Mathlib.Tactic

/-! Exact integer residuals for a rational Gram factor. -/

namespace PeriodicAcoustic.GaussianGramResidual

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

def pairToComplex (v : ℤ × ℤ) : ℂ := ⟨v.1, v.2⟩

def toComplexMatrix {ι κ : Type*} (a : Matrix ι κ (ℤ × ℤ)) : Matrix ι κ ℂ :=
  a.map pairToComplex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Clear denominators in `A - (B / D) * (B / D)ᴴ - d I`. -/
def residualPair (a : Matrix ι ι (ℤ × ℤ)) (b : Matrix ι κ (ℤ × ℤ))
    (D d : ℤ) (i j : ι) : ℤ × ℤ :=
  (D ^ 2 * (a i j).1 - (∑ k, ((b i k).1 * (b j k).1 + (b i k).2 * (b j k).2)) -
    (if i = j then D ^ 2 * d else 0),
    D ^ 2 * (a i j).2 - (∑ k, ((b i k).2 * (b j k).1 - (b i k).1 * (b j k).2)))

/-- An integer upper bound for the absolute row sum of the residual. -/
def residualRowSize (a : Matrix ι ι (ℤ × ℤ)) (b : Matrix ι κ (ℤ × ℤ))
    (D d : ℤ) (i : ι) : ℕ :=
  ∑ j, ((residualPair a b D d i j).1.natAbs + (residualPair a b D d i j).2.natAbs)

omit [Fintype ι] in
private theorem cast_residualPair (a : Matrix ι ι (ℤ × ℤ)) (b : Matrix ι κ (ℤ × ℤ))
    (D d : ℤ) (i j : ι) :
    pairToComplex (residualPair a b D d i j) =
      (((D : ℂ) ^ 2) • toComplexMatrix a - toComplexMatrix b * (toComplexMatrix b)ᴴ -
        Matrix.diagonal (fun _ : ι => (D : ℂ) ^ 2 * (d : ℂ))) i j := by
  have hD : ((D : ℂ) ^ 2).re = (D : ℝ) ^ 2 := by simp [pow_two, Complex.mul_re]
  have hDi : ((D : ℂ) ^ 2).im = 0 := by simp [pow_two, Complex.mul_im]
  apply Complex.ext
  · simp only [pairToComplex, residualPair, toComplexMatrix, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.sub_re,
      Complex.re_sum, smul_eq_mul, Complex.mul_re, hD, hDi, zero_mul, sub_zero,
      Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, Int.cast_sub, Int.cast_mul,
      Int.cast_add, Int.cast_pow, Int.cast_sum]
    by_cases h : i = j
    · subst j
      simp [hD, hDi, Complex.mul_re]
    · simp [h]
  · simp only [pairToComplex, residualPair, toComplexMatrix, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.sub_im,
      Complex.im_sum, smul_eq_mul, Complex.mul_im, hD, hDi, zero_mul, add_zero,
      Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, Int.cast_sub, Int.cast_mul,
      Int.cast_add, Int.cast_pow, Int.cast_sum]
    have hSum : (∑ k, (((b i k).2 : ℝ) * (b j k).1 - (b i k).1 * (b j k).2)) =
        ∑ k, (-(((b i k).1 : ℝ) * (b j k).2) + (b i k).2 * (b j k).1) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hSum]
    by_cases h : i = j
    · subst j
      simp [hD, hDi, Complex.mul_im]
    · simp [Matrix.diagonal_apply_ne _ h]

omit [Fintype ι] [DecidableEq ι] in
private theorem scaled_gram (b : Matrix ι κ (ℤ × ℤ)) (D : ℤ) :
    (((D : ℂ)⁻¹ • toComplexMatrix b) * ((D : ℂ)⁻¹ • toComplexMatrix b)ᴴ) =
      ((D : ℂ) ^ 2)⁻¹ • (toComplexMatrix b * (toComplexMatrix b)ᴴ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
    Complex.star_def, map_mul, map_inv₀, map_intCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← inv_pow]
  ring

/-- A strict integer row bound on the rational Gram certificate implies
positive definiteness of the exact Hermitian matrix. -/
theorem posDef_of_gaussian_gram_residual (a : Matrix ι ι (ℤ × ℤ))
    (b : Matrix ι κ (ℤ × ℤ)) (D d : ℤ) (hD : D ≠ 0)
    (hA : (toComplexMatrix a).IsHermitian)
    (hRow : ∀ i, (residualRowSize a b D d i : ℤ) < D ^ 2 * d) :
    (toComplexMatrix a).PosDef := by
  let L := (D : ℂ)⁻¹ • toComplexMatrix b
  let E := toComplexMatrix a - L * Lᴴ - Matrix.diagonal (fun _ : ι => (d : ℂ))
  have hD' : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hPos : 0 < (D : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hD)
  have hE (i j : ι) : (D : ℂ)^2 * E i j = pairToComplex (residualPair a b D d i j) := by
    rw [cast_residualPair]
    simp only [E, L, scaled_gram, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hdiag : (D : ℂ) ^ 2 * (Matrix.diagonal (fun _ : ι => (d : ℂ))) i j =
        (Matrix.diagonal (fun _ : ι => (D : ℂ) ^ 2 * (d : ℂ))) i j := by
      by_cases h : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD'), one_mul, hdiag]
  have hRealAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have hTerm (i j : ι) : (D : ℝ) ^ 2 * ‖E i j‖ ≤
      ((residualPair a b D d i j).1.natAbs : ℝ) + ((residualPair a b D d i j).2.natAbs : ℝ) := by
    calc
      _ = ‖(D : ℂ) ^ 2 * E i j‖ := by rw [norm_mul, norm_pow, Complex.norm_intCast, sq_abs]
      _ = ‖pairToComplex (residualPair a b D d i j)‖ := congrArg norm (hE i j)
      _ ≤ _ := by
        simpa only [pairToComplex, hRealAbs] using
          Complex.norm_le_abs_re_add_abs_im (pairToComplex (residualPair a b D d i j))
  apply hermitian_posDef_of_gram_residual hA L (d : ℝ)
  intro i
  change (∑ j, ‖E i j‖) < (d : ℝ)
  apply (mul_lt_mul_iff_right₀ hPos).mp
  rw [Finset.mul_sum]
  apply lt_of_le_of_lt (Finset.sum_le_sum fun j _ => hTerm i j)
  have hr : ((residualRowSize a b D d i : ℤ) : ℝ) < (D : ℝ) ^ 2 * (d : ℝ) := by
    exact_mod_cast hRow i
  simpa [residualRowSize, Nat.cast_sum, Nat.cast_add] using hr

end PeriodicAcoustic.GaussianGramResidual

