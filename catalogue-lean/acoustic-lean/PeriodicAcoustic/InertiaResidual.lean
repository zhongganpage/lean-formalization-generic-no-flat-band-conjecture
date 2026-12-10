import PeriodicAcoustic.InertiaCertificate
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Rounded finite factors with exact residual control. A row-sum bound
for the symmetric residual shifts the two inertia comparisons oppositely. -/

noncomputable section

open Matrix QuadraticMap
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Inertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem symmetric_average (f : ι → ι → ℝ) :
    (∑ i, ∑ j, (f i j + f j i)/2) = ∑ i, ∑ j, f i j := by
  simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  ring

/-- A real symmetric row-sum residual bound controls the error of the whole
quadratic form, including off-diagonal interactions. -/
theorem abs_form_le_of_row_bounds (R : Matrix ι ι ℝ) (hR : R.IsSymm)
    (δ : ℝ) (hb : ∀ i, ∑ j, |R i j| ≤ δ) (x : ι → ℝ) :
    |R.toQuadraticForm' x| ≤ δ * ∑ i, x i ^ 2 := by
  let f (i j : ι) := |R i j| * x i^2
  have hq : R.toQuadraticForm' x = ∑ i, ∑ j, x i * R i j * x j := Matrix.toBilin'_apply _ _ _
  rw [hq]
  calc
    _ ≤ ∑ i, ∑ j, |x i * R i j * x j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i, ∑ j, (f i j + f j i)/2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h : |x i| * |x j| ≤ (x i^2 + x j^2)/2 := by
        nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      dsimp only [f]
      rw [hR.apply j i, abs_mul, abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (R j i))]
    _ = ∑ i, ∑ j, f i j := symmetric_average f
    _ ≤ δ * ∑ i, x i^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      change ∑ j, |R i j| * x i^2 ≤ _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

/-- Matrix represented by the submitted rational factors. -/
def RationalFactor.product (c : RationalFactor ι) : Matrix ι ι ℚ :=
  c.transformᵀ * diagonal c.pivots * c.transform

/-- Check the finite residual, symmetry, and a left inverse using rational
arithmetic. A positive residual allowance permits approximate factors. -/
def RationalFactor.passesWithError (c : RationalFactor ι) (A : Matrix ι ι ℚ) (δ : ℚ) : Bool :=
  decide (c.leftInverse * c.transform = 1 ∧
    (A - c.product)ᵀ = A - c.product ∧ ∀ i, ∑ j, |(A - c.product) i j| ≤ δ)

noncomputable def squaredNorm (ι : Type*) [Fintype ι] : QuadraticForm ℝ (ι → ℝ) :=
  weightedSumSquares ℝ (fun _ : ι => (1 : ℝ))

theorem RationalFactor.soundWithError (c : RationalFactor ι) (A : Matrix ι ι ℚ) (δ : ℚ)
    (hc : c.passesWithError A δ = true) :
    sigNeg ((realMatrix A).toQuadraticForm' + (δ : ℝ) • squaredNorm ι) ≤ c.negativeCount ∧
      c.negativeCount ≤ sigNeg ((realMatrix A).toQuadraticForm' - (δ : ℝ) • squaredNorm ι) := by
  obtain ⟨hi, hs, hr⟩ := of_decide_eq_true hc
  have hp : c.passes c.product = true := decide_eq_true ⟨hi, rfl⟩
  have cnt := (c.sound c.product hp).1
  let R := realMatrix (A - c.product)
  have hsym : R.IsSymm := by
    change (realMatrix (A - c.product))ᵀ = realMatrix (A - c.product)
    exact congrArg realMatrix hs
  have hrow (i : ι) : ∑ j, |R i j| ≤ (δ : ℝ) := by
    change ∑ j, |((A - c.product) i j : ℝ)| ≤ (δ : ℝ)
    exact_mod_cast hr i
  have hq (x : ι → ℝ) :
      R.toQuadraticForm' x = (realMatrix A).toQuadraticForm' x - (realMatrix c.product).toQuadraticForm' x := by
    have h : R = realMatrix A - realMatrix c.product := map_sub (Rat.castHom ℝ).mapMatrix _ _
    simp only [form_apply, h, sub_mulVec, dotProduct_sub]
  have hnorm (x : ι → ℝ) : squaredNorm ι x = ∑ i, x i^2 := by
    simp [squaredNorm, weightedSumSquares_apply, pow_two]
  have hbound (x : ι → ℝ) := abs_le.mp (abs_form_le_of_row_bounds R hsym (δ : ℝ) hrow x)
  rw [← cnt]
  constructor <;> apply sigNeg_antitone <;> intro x
  · have hx := (hbound x).1
    rw [hq] at hx
    change _ ≤ (realMatrix A).toQuadraticForm' x + (δ : ℝ) * squaredNorm ι x
    rw [hnorm]
    linarith
  · have hx := (hbound x).2
    rw [hq] at hx
    change (realMatrix A).toQuadraticForm' x - (δ : ℝ) * squaredNorm ι x ≤ _
    rw [hnorm]
    linarith

namespace Example

def roundedComparison : Matrix (Fin 3) (Fin 3) ℚ := !![2, 1, 1/100; 1, -1, 3; 1/100, 3, -6]

theorem rounded_passes : factor.passesWithError roundedComparison (1/100) = true := by decide +kernel
theorem smaller_error_rejected : factor.passesWithError roundedComparison (1/101) = false := by decide +kernel

end Example
end PeriodicAcoustic.Inertia
