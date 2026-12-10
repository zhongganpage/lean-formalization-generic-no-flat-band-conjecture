import PeriodicAcoustic.Class59Arithmetic
import Mathlib.Tactic.FieldSimp

/-! Weighted row sums for the Class 59 error matrix and the resulting
signed-form implication. The physical comparison is an explicit input. -/

open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class59

noncomputable section

private theorem sum_symmetrize {ι : Type*} [Fintype ι] (f : ι → ι → ℝ) :
    (∑ i, ∑ j, (f i j + f j i)/2) = ∑ i, ∑ j, f i j := by
  simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  ring

/-- A positive weighting gives a quadratic upper bound from the real
row sums of a symmetric entrywise nonnegative matrix. -/
theorem weighted_row_upper {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (x z : ι → ℝ) (hx : ∀ i, 0 < x i) :
    (∑ i, ∑ j, A i j * z i * z j) ≤
      ∑ i, ((∑ j, A i j * x j)/x i) * z i ^ 2 := by
  let y := fun i => z i / x i
  let f := fun i j => A i j * x i * x j * y i ^ 2
  have hy (i : ι) : x i * y i = z i := by
    dsimp [y]
    field_simp [ne_of_gt (hx i)]
  have hpair (i j : ι) : A i j * z i * z j ≤ (f i j + f j i)/2 := by
    calc
      _ = (A i j * x i * x j) * (y i * y j) := by
        rw [← hy i, ← hy j]
        ring
      _ ≤ (A i j * x i * x j) * ((y i ^ 2 + y j ^ 2)/2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (y i - y j)])
          (mul_nonneg (mul_nonneg (hn i j) (hx i).le) (hx j).le)
      _ = _ := by
        dsimp [f]
        rw [hs j i]
        ring
  calc
    _ ≤ ∑ i, ∑ j, (f i j + f j i)/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = ∑ i, ∑ j, f i j := sum_symmetrize f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have he (j : ι) : f i j = (A i j * x j) * (z i ^ 2 / x i) := by
        dsimp [f, y]
        field_simp [ne_of_gt (hx i)]
      simp_rw [he]
      rw [← Finset.sum_mul]
      ring

def errorForm (z : Fin 6 → ℝ) : ℝ := ∑ i, ∑ j, (R i j : ℝ) * z i * z j

def gapForm (z : Fin 6 → ℝ) : ℝ := ∑ i, (gap i : ℝ) * z i ^ 2

/-- The rational certificate gives an explicit coercive margin in the real
six-pair form. -/
theorem gap_sub_error_ge (z : Fin 6 → ℝ) :
    (1/500 : ℝ) * (∑ i, z i ^ 2) ≤ gapForm z - errorForm z := by
  let x : Fin 6 → ℝ := fun i => testVector i
  have hx (i : Fin 6) : 0 < x i := by
    change 0 < (testVector i : ℝ)
    exact_mod_cast (gap_margin_certificate i).1
  have hRow (i : Fin 6) : (∑ j, (R i j : ℝ) * x j) ≤ ((gap i : ℝ) - 1/500) * x i := by
    have hr : (∑ j, R i j * testVector j) ≤ (gap i - 1/500) * testVector i := by
      have hrx := rx_certificate i
      change (∑ j, R i j * testVector j) < rxUpper i at hrx
      nlinarith only [hrx, (gap_margin_certificate i).2]
    have hr' : ((∑ j, R i j * testVector j : ℚ) : ℝ) ≤
        (((gap i - 1/500) * testVector i : ℚ) : ℝ) := by exact_mod_cast hr
    push_cast at hr'
    exact hr'
  have hup := weighted_row_upper (fun i j => (R i j : ℝ))
    (fun i j => by exact_mod_cast R_nonnegative i j)
    (fun i j => by exact_mod_cast R_symmetric i j) x z hx
  have hsum : (∑ i, ((∑ j, (R i j : ℝ) * x j)/x i) * z i ^ 2) ≤
      ∑ i, ((gap i : ℝ) - 1/500) * z i ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hx i)).mpr (hRow i)) (sq_nonneg _)
  have hsplit :
      (∑ i, ((gap i : ℝ) - 1/500) * z i ^ 2) =
        gapForm z - (1/500 : ℝ) * ∑ i, z i ^ 2 := by
    simp only [gapForm, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have herror : errorForm z ≤ gapForm z - (1/500 : ℝ) * ∑ i, z i ^ 2 :=
    hup.trans (hsum.trans_eq hsplit)
  linarith only [herror]

/-- A kernel whose divided signed form vanishes has zero retained pair
norms and zero positive tail, provided the physical signed lower bound
has been established. -/
theorem pairNorms_and_tail_eq_zero {z : Fin 6 → ℝ} {tail signed : ℝ}
    (htail : 0 ≤ tail) (hsigned : signed = 0)
    (hPhysical : gapForm z - errorForm z + tail ≤ signed) :
    z = 0 ∧ tail = 0 := by
  have hnorm : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  have hcoer := gap_sub_error_ge z
  have hsum : (∑ i, z i ^ 2) = 0 := by
    linarith only [hnorm, hcoer, htail, hsigned, hPhysical]
  refine ⟨funext fun i => ?_, by linarith only [hnorm, hcoer, htail, hsigned, hPhysical]⟩
  have hi : z i ^ 2 ≤ ∑ j, z j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  change z i = 0
  rw [hsum] at hi
  nlinarith only [hi, sq_nonneg (z i)]

/-- Exact conversion of the normalized cutoff into physical energy. -/
theorem comparisonCutoff_physical (E : ℝ) :
    (comparisonCutoff : ℝ) ≤ E / (4 * Real.pi ^ 2) ↔ 2233052 * Real.pi ^ 2 ≤ E := by
  rw [le_div_iff₀ (by positivity : 0 < (4 : ℝ) * Real.pi ^ 2)]
  norm_num [comparisonCutoff]
  ring_nf

end
end PeriodicAcoustic.Class59
