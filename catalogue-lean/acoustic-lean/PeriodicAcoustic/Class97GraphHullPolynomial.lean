import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Polynomial degrees and nonsingular corner matrices for the literal
single-frequency graph example. -/

noncomputable section
open Polynomial
open scoped Matrix

namespace PeriodicAcoustic.Class97

/-- The transverse scalar after multiplication by z squared. -/
def graphAngularProfilePolynomial : ℂ[X] :=
  monomial 0 (Complex.I / 20) + monomial 1 (1 / 20) + monomial 2 3 +
    monomial 3 (1 / 20) + monomial 4 (-Complex.I / 20)

theorem graphAngularProfilePolynomial_coeff_zero :
    graphAngularProfilePolynomial.coeff 0 = Complex.I / 20 := by
  norm_num [graphAngularProfilePolynomial, coeff_add, coeff_monomial]

theorem graphAngularProfilePolynomial_coeff_four :
    graphAngularProfilePolynomial.coeff 4 = -Complex.I / 20 := by
  norm_num [graphAngularProfilePolynomial, coeff_add, coeff_monomial]

private theorem graphAngularProfilePolynomial_ne_zero : graphAngularProfilePolynomial ≠ 0 := by
  intro h
  have hh := graphAngularProfilePolynomial_coeff_zero
  rw [h, coeff_zero] at hh
  exact div_ne_zero Complex.I_ne_zero (by norm_num) hh.symm

theorem graphAngularProfilePolynomial_degree :
    graphAngularProfilePolynomial.natDegree = 4 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · have h (i : ℕ) (hi : i ≤ 4) (c : ℂ) : (monomial i c).natDegree ≤ 4 :=
      natDegree_monomial_le c |>.trans hi
    unfold graphAngularProfilePolynomial
    repeat first | apply natDegree_add_le_of_degree_le | exact h _ (by omega) _
  · rw [graphAngularProfilePolynomial_coeff_four]
    exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)

theorem graphAngularProfilePolynomial_leadingCoeff :
    graphAngularProfilePolynomial.leadingCoeff = -Complex.I / 20 := by
  rw [leadingCoeff, graphAngularProfilePolynomial_degree, graphAngularProfilePolynomial_coeff_four]

private def graphForward (r : ℂ) : ℂ[X] := 1 - C r * X

private theorem graphForward_degree {r : ℂ} (hr : r ≠ 0) :
    (graphForward r).natDegree = 1 := by
  unfold graphForward
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · have h₁ : (1 : ℂ[X]).natDegree ≤ 1 := by simp
    have h₂ : (C r * X).natDegree ≤ 1 := (natDegree_C_mul_X r hr).le
    simpa only [max_self] using natDegree_sub_le_of_le h₁ h₂
  · have he : (1 - C r * X : ℂ[X]).coeff 1 = -r := by
      norm_num [coeff_sub, coeff_one, coeff_C_mul]
    rw [he]
    exact neg_ne_zero.mpr hr

private theorem graphForward_ne_zero {r : ℂ} (hr : r ≠ 0) : graphForward r ≠ 0 := by
  intro h
  have hd := graphForward_degree hr
  rw [h, natDegree_zero] at hd
  omega

private theorem graphForward_leadingCoeff {r : ℂ} (hr : r ≠ 0) :
    (graphForward r).leadingCoeff = -r := by
  rw [leadingCoeff, graphForward_degree hr]
  norm_num [graphForward, coeff_sub, coeff_one, coeff_C_mul]

/-- The direct term uses a=b=3. The reflected +1 coefficient with m
differentiated factors uses a=4-m and b=2-m. The shift is -(b+2). -/
def graphAngularCleared (r : ℂ) (a b : ℕ) : ℂ[X] :=
  graphForward r ^ a * (X - C r)^b * graphAngularProfilePolynomial

theorem graphAngularCleared_eval (r z : ℂ) (hz : z ≠ 0) (a b : ℕ) :
    z ^ (-((b + 2 : ℕ) : ℤ)) * (graphAngularCleared r a b).eval z =
      (1 - r*z)^a * (1 - r*z⁻¹)^b * (z ^ (-2 : ℤ) * graphAngularProfilePolynomial.eval z) := by
  have he : z - r = z * (1 - r*z⁻¹) := by
    field_simp [hz]
  simp only [graphAngularCleared, graphForward, eval_mul, eval_pow, eval_sub, eval_one,
    eval_C, eval_X, zpow_neg, zpow_natCast, he, mul_pow, pow_add]
  field_simp [hz]

theorem graphAngularCleared_degree {r : ℂ} (hr : r ≠ 0) (a b : ℕ) :
    (graphAngularCleared r a b).natDegree = a+b+4 := by
  rw [graphAngularCleared,
    natDegree_mul (mul_ne_zero (pow_ne_zero _ (graphForward_ne_zero hr))
      (pow_ne_zero _ (X_sub_C_ne_zero r))) graphAngularProfilePolynomial_ne_zero,
    natDegree_mul (pow_ne_zero _ (graphForward_ne_zero hr)) (pow_ne_zero _ (X_sub_C_ne_zero r)),
    natDegree_pow, natDegree_pow, graphForward_degree hr, natDegree_X_sub_C,
    graphAngularProfilePolynomial_degree, mul_one, mul_one]

theorem graphAngularCleared_coeff_zero (r : ℂ) (a b : ℕ) :
    (graphAngularCleared r a b).coeff 0 = (-r)^b * (Complex.I / 20) := by
  rw [coeff_zero_eq_eval_zero]
  simp only [graphAngularCleared, graphForward, eval_mul, eval_pow, eval_sub, eval_one,
    eval_C, eval_X, mul_zero, sub_zero, one_pow, one_mul, zero_sub,
    ← coeff_zero_eq_eval_zero graphAngularProfilePolynomial, graphAngularProfilePolynomial_coeff_zero]

theorem graphAngularCleared_leadingCoeff {r : ℂ} (hr : r ≠ 0) (a b : ℕ) :
    (graphAngularCleared r a b).leadingCoeff = (-r)^a * (-Complex.I / 20) := by
  simp only [graphAngularCleared, leadingCoeff_mul, leadingCoeff_pow, graphForward_leadingCoeff hr,
    leadingCoeff_X_sub_C, one_pow, mul_one, graphAngularProfilePolynomial_leadingCoeff]

/-- Coefficients of the cleared polynomial with its Laurent shift restored. -/
def graphAngularLaurentCoeff (r : ℂ) (a b : ℕ) (k : ℤ) : ℂ :=
  if 0 ≤ k + (b : ℤ) + 2 then (graphAngularCleared r a b).coeff (k + (b : ℤ) + 2).toNat else 0

theorem graphAngularLaurentCoeff_zero_below (r : ℂ) (a b : ℕ) (k : ℤ)
    (hk : k < -(b : ℤ)-2) : graphAngularLaurentCoeff r a b k = 0 := by
  unfold graphAngularLaurentCoeff
  rw [ite_eq_right (by omega)]

theorem graphAngularLaurentCoeff_zero_above {r : ℂ} (hr : r ≠ 0) (a b : ℕ) (k : ℤ)
    (hk : (a : ℤ)+2 < k) : graphAngularLaurentCoeff r a b k = 0 := by
  unfold graphAngularLaurentCoeff
  rw [ite_eq_left (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  rw [graphAngularCleared_degree hr]
  omega

theorem graphAngularLaurentCoeff_bottom (r : ℂ) (a b : ℕ) :
    graphAngularLaurentCoeff r a b (-(b : ℤ)-2) = (-r)^b * (Complex.I / 20) := by
  unfold graphAngularLaurentCoeff
  rw [show -(b : ℤ)-2+(b : ℤ)+2 = 0 by omega]
  simpa only [le_refl, ite_true, Int.toNat_zero] using graphAngularCleared_coeff_zero r a b

theorem graphAngularLaurentCoeff_top {r : ℂ} (hr : r ≠ 0) (a b : ℕ) :
    graphAngularLaurentCoeff r a b ((a : ℤ)+2) = (-r)^a * (-Complex.I / 20) := by
  unfold graphAngularLaurentCoeff
  rw [ite_eq_left (by omega),
    show ((a : ℤ)+2+(b : ℤ)+2).toNat = a+b+4 by omega,
    ← graphAngularCleared_degree hr]
  exact graphAngularCleared_leadingCoeff hr a b

theorem graphAngularLaurentCoeff_eval_sum {r z : ℂ} (hr : r ≠ 0) (hz : z ≠ 0) (a b : ℕ) :
    (∑ i ∈ Finset.range (a+b+5),
      graphAngularLaurentCoeff r a b ((i : ℤ) - ((b + 2 : ℕ) : ℤ)) *
        z^((i : ℤ) - ((b + 2 : ℕ) : ℤ))) =
      z^(-((b + 2 : ℕ) : ℤ)) * (graphAngularCleared r a b).eval z := by
  rw [Polynomial.eval_eq_sum_range, graphAngularCleared_degree hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (i : ℤ) - ((b + 2 : ℕ) : ℤ) + (b : ℤ) + 2 = i := by omega
  simp only [graphAngularLaurentCoeff, he, Int.natCast_nonneg, ite_true, Int.toNat_natCast,
    zpow_sub₀ hz, zpow_neg, zpow_natCast]
  ring

/-- The constant part of the reflection Jacobian as a polynomial in 1/Q. -/
def graphVertexJacobian : Matrix (Fin 3) (Fin 3) ℂ := !![-1,-1,0; 0,1,0; 0,0,1]

private def graphVertexEntry : Matrix (Fin 3) (Fin 3) ℂ := !![0,1,0; 0,0,0; 0,0,0]

/-- The +1 axial coefficient table before the independent y₂ multiplier
and the overall factor 1/2. -/
def graphPositiveAxialAngularCoeff (r : ℂ) (k : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let J := graphVertexJacobian
  let B := graphVertexEntry
  graphAngularLaurentCoeff r 3 3 k • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
    graphAngularLaurentCoeff r 4 2 k • (J * Jᵀ) +
    ((1-r^2) * graphAngularLaurentCoeff r 3 1 k) • (B * Jᵀ + J * Bᵀ) +
    ((1-r^2)^2 * graphAngularLaurentCoeff r 2 0 k) • (B * Bᵀ)

theorem graphPositiveAxialAngularCoeff_zero_outside {r : ℂ} (hr : r ≠ 0) {k : ℤ}
    (hk : k < -5 ∨ 6 < k) : graphPositiveAxialAngularCoeff r k = 0 := by
  rcases hk with hk|hk
  · simp [graphPositiveAxialAngularCoeff,
      graphAngularLaurentCoeff_zero_below r 3 3 k (by omega),
      graphAngularLaurentCoeff_zero_below r 4 2 k (by omega),
      graphAngularLaurentCoeff_zero_below r 3 1 k (by omega),
      graphAngularLaurentCoeff_zero_below r 2 0 k (by omega)]
  · simp [graphPositiveAxialAngularCoeff,
      graphAngularLaurentCoeff_zero_above hr 3 3 k (by omega),
      graphAngularLaurentCoeff_zero_above hr 4 2 k (by omega),
      graphAngularLaurentCoeff_zero_above hr 3 1 k (by omega),
      graphAngularLaurentCoeff_zero_above hr 2 0 k (by omega)]

theorem graphPositiveAxialAngularCoeff_left (r : ℂ) :
    graphPositiveAxialAngularCoeff r (-5) =
      ((-r)^3 * (Complex.I / 20)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := graphAngularLaurentCoeff_bottom r 3 3
  norm_num at h
  simp only [graphPositiveAxialAngularCoeff, h,
    graphAngularLaurentCoeff_zero_below r 4 2 (-5) (by omega),
    graphAngularLaurentCoeff_zero_below r 3 1 (-5) (by omega),
    graphAngularLaurentCoeff_zero_below r 2 0 (-5) (by omega),
    zero_smul, mul_zero, add_zero]

theorem graphPositiveAxialAngularCoeff_right {r : ℂ} (hr : r ≠ 0) :
    graphPositiveAxialAngularCoeff r 6 =
      ((-r)^4 * (-Complex.I / 20)) • (graphVertexJacobian * graphVertexJacobianᵀ) := by
  have h := graphAngularLaurentCoeff_top hr 4 2
  norm_num at h
  simp only [graphPositiveAxialAngularCoeff, h,
    graphAngularLaurentCoeff_zero_above hr 3 3 6 (by omega),
    graphAngularLaurentCoeff_zero_above hr 3 1 6 (by omega),
    graphAngularLaurentCoeff_zero_above hr 2 0 6 (by omega),
    zero_smul, mul_zero, add_zero, zero_add]

private theorem graphVertexJacobian_det : graphVertexJacobian.det = -1 := by
  norm_num [graphVertexJacobian, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Both endpoints of the exact +1 angular coefficient table have full rank. -/
theorem graphPositiveAxialAngularCoeff_nonsingular {r : ℂ} (hr : r ≠ 0) :
    (graphPositiveAxialAngularCoeff r (-5)).det ≠ 0 ∧
      (graphPositiveAxialAngularCoeff r 6).det ≠ 0 := by
  have h₁ : (-r)^3 * (Complex.I / 20) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hr)) (div_ne_zero Complex.I_ne_zero (by norm_num))
  have h₂ : (-r)^4 * (-Complex.I / 20) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hr))
      (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))
  rw [graphPositiveAxialAngularCoeff_left, graphPositiveAxialAngularCoeff_right hr]
  constructor
  · simp [h₁]
  · simp [Matrix.det_mul, Matrix.det_transpose, graphVertexJacobian_det, h₂]

/-- The positive axial table including the independent y₂ Fourier factor. -/
def graphPositiveFullAngularCoeff (r : ℂ) (k l : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1/2 : ℂ) * graphAngularLaurentCoeff r 0 0 l) • graphPositiveAxialAngularCoeff r k

theorem graphPositiveFullAngularCoeff_zero_outside {r : ℂ} (hr : r ≠ 0) {k l : ℤ}
    (h : (k < -5 ∨ 6 < k) ∨ (l < -2 ∨ 2 < l)) :
    graphPositiveFullAngularCoeff r k l = 0 := by
  rcases h with hk|(hl|hl)
  · simp [graphPositiveFullAngularCoeff, graphPositiveAxialAngularCoeff_zero_outside hr hk]
  · simp [graphPositiveFullAngularCoeff, graphAngularLaurentCoeff_zero_below r 0 0 l (by omega)]
  · simp [graphPositiveFullAngularCoeff, graphAngularLaurentCoeff_zero_above hr 0 0 l (by omega)]

/-- Each of the four corners at positive axial frequency is nonsingular. -/
theorem graphPositiveFullAngularCoeff_corner {r : ℂ} (hr : r ≠ 0) {k l : ℤ}
    (hk : k = -5 ∨ k = 6) (hl : l = -2 ∨ l = 2) :
    (graphPositiveFullAngularCoeff r k l).det ≠ 0 := by
  have hk' : (graphPositiveAxialAngularCoeff r k).det ≠ 0 := by
    rcases hk with rfl|rfl
    · exact (graphPositiveAxialAngularCoeff_nonsingular hr).1
    · exact (graphPositiveAxialAngularCoeff_nonsingular hr).2
  have hl' : graphAngularLaurentCoeff r 0 0 l ≠ 0 := by
    rcases hl with rfl|rfl
    · have h := graphAngularLaurentCoeff_bottom r 0 0
      norm_num at h
      rw [h]
      exact div_ne_zero Complex.I_ne_zero (by norm_num)
    · have h := graphAngularLaurentCoeff_top hr 0 0
      norm_num at h
      rw [h]
      exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)
  simp [graphPositiveFullAngularCoeff, hk', hl']

end PeriodicAcoustic.Class97
