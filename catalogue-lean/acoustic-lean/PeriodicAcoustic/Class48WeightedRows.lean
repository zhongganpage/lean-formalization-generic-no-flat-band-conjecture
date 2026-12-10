import PeriodicAcoustic.Class48RowCertificate
import Mathlib.Data.Real.Basic

/-! A symmetric off-diagonal comparison on a finite restriction,
with one positive weight per row. -/

noncomputable section

namespace PeriodicAcoustic.Class48

open scoped BigOperators

/-- The weighted Young inequality used for the off-diagonal pairs. -/
theorem weightedYoung (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ (b/a)*x^2+(a/b)*y^2 := by
  have hab : 0 < a*b := mul_pos ha hb
  apply (le_of_mul_le_mul_right · hab)
  calc
    _ ≤ (b*x)^2+(a*y)^2 := by nlinarith only [sq_nonneg (b*x-a*y)]
    _ = _ := by field_simp [ha.ne',hb.ne']

/-- A rowwise weighted gap bounds the entire finite quadratic form.
The edge envelope counts each unoriented off-diagonal twice. -/
theorem finite_weightedRows_lower {ι : Type*} (S : Finset ι)
    (weight diag margin u : ι → ℝ) (edge : ι → ι → ℝ)
    (hWeight : ∀ i ∈ S, 0 < weight i) (hEdge : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ edge i j)
    (hSymm : ∀ i ∈ S, ∀ j ∈ S, edge i j = edge j i)
    (hRow : ∀ i ∈ S, margin i + (∑ j ∈ S, edge i j*(weight j/weight i)) ≤ diag i) :
    (∑ i ∈ S, margin i*(u i)^2) ≤
      (∑ i ∈ S, diag i*(u i)^2) - ∑ i ∈ S, ∑ j ∈ S, edge i j*u i*u j := by
  let D (i j : ι) := edge i j*(weight j/weight i)*(u i)^2
  have hEdgeBound (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      2*(edge i j*u i*u j) ≤ D i j+D j i := by
    have h := mul_le_mul_of_nonneg_left (weightedYoung (weight i) (weight j) (u i) (u j)
      (hWeight i hi) (hWeight j hj)) (hEdge i hi j hj)
    unfold D
    rw [← hSymm i hi j hj]
    nlinarith only [h]
  have hSymmSum : (∑ i ∈ S, ∑ j ∈ S, D j i) = ∑ i ∈ S, ∑ j ∈ S, D i j :=
    Finset.sum_comm
  have hDouble :
      2*(∑ i ∈ S, ∑ j ∈ S, edge i j*u i*u j) ≤ 2*(∑ i ∈ S, ∑ j ∈ S, D i j) := by
    have h := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hEdgeBound i j hi hj))
    simp only [Finset.sum_add_distrib] at h
    rw [hSymmSum] at h
    simpa only [Finset.mul_sum,two_mul,Finset.sum_add_distrib] using h
  have hDiag : (∑ i ∈ S, margin i*(u i)^2)+(∑ i ∈ S, ∑ j ∈ S, D i j) ≤
      ∑ i ∈ S, diag i*(u i)^2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    dsimp only [D]
    rw [← Finset.sum_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (hRow i hi) (sq_nonneg _)
  linarith only [hDouble,hDiag]

end PeriodicAcoustic.Class48
