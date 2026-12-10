import PeriodicAcoustic.Class97GraphFourier
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! The exact transverse Schur coefficients of the literal diagonal graph seed. -/

noncomputable section

open UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class97

def graphSliceAxial (a b d : ℝ) : ℝ := a + b + b * d^2

def graphSliceSchur (a b d : ℝ) : ℝ :=
  a + b - (b*d)^2 / graphSliceAxial a b d

def graphSliceAspectSq (a b d : ℝ) : ℝ :=
  (a + b + 2) / graphSliceSchur a b d

def graphSliceMatrix (a b d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![graphSliceAxial a b d, b*d, 0;
     b*d, a+b, 0;
     0, 0, a+b+2]

private theorem add_reflected_diagonal (a b d : ℝ) :
    Matrix.diagonal ![a,a,a+1] +
      (!![-1,d,0;0,1,0;0,0,1] : Matrix (Fin 3) (Fin 3) ℝ) *
        Matrix.diagonal ![b,b,b+1] *
        (!![-1,d,0;0,1,0;0,0,1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
       graphSliceMatrix a b d := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [graphSliceMatrix, graphSliceAxial, Fin.sum_univ_three] <;> ring

def diagonalGraphSeed (h : Cell → ℝ) : Field :=
  fun x i j =>
    let a := 3 + (fourier 1 (x 0)).re
    h x * Matrix.diagonal ![a,a,a+1] i j

/-- The paper's diagonal seed gives a block diagonal Schur metric even
though the full physical tensor has a graph-induced mixed entry. -/
theorem diagonalGraphSeed_tensor
    (ψ Q h : Cell → ℝ) (hψ : TransverseFunction ψ) (hQ : TransverseFunction Q)
    (hh : TransverseFunction h) (x : Cell)
    (hz : realCoordinateDeriv 2 (fun y => 2 * ψ y) x = 0) :
    fieldMatrix (graphSymmetrize ψ Q (diagonalGraphSeed h)) x =
      (Q x * h x) • graphSliceMatrix (3 + (fourier 1 (x 0)).re)
        (3 + (fourier 1 (graphMirror ψ x 0)).re)
        (realCoordinateDeriv 1 (fun y => 2 * ψ y) x) := by
  let D := fun a : ℝ => Matrix.diagonal ![a,a,a+1]
  let a := 3 + (fourier 1 (x 0)).re
  let b := 3 + (fourier 1 (graphMirror ψ x 0)).re
  let d := realCoordinateDeriv 1 (fun y => 2 * ψ y) x
  let J : Matrix (Fin 3) (Fin 3) ℝ := !![-1,d,0;0,1,0;0,0,1]
  have hJ : graphJacobian ψ x = J := by simp only [graphJacobian, hz, J, d]
  have hH : h (graphMirror ψ x) = h x := hh _ _ (fun _ hi => graphMirror_transverse ψ x hi)
  have hRef := graphReflectTensor_jacobian hψ (diagonalGraphSeed h) x
  change fieldMatrix (graphReflectTensor ψ (diagonalGraphSeed h)) x =
    graphJacobian ψ x * (h (graphMirror ψ x) • D b) * (graphJacobian ψ x)ᵀ at hRef
  rw [hJ, hH, Matrix.mul_smul, Matrix.smul_mul] at hRef
  calc
    _ = Q x • (h x • D a + fieldMatrix (graphReflectTensor ψ (diagonalGraphSeed h)) x) := by
      ext i j
      exact graphSymmetrize_eq_seed_plus_reflected hψ hQ (diagonalGraphSeed h) x i j
    _ = (Q x * h x) • (D a + J * D b * Jᵀ) := by rw [hRef, ← smul_add, smul_smul]
    _ = _ := by rw [show D a + J * D b * Jᵀ = _ from add_reflected_diagonal a b d]

theorem graphSliceSchur_le_sum (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    graphSliceSchur a b d ≤ a+b := by
  have hc : 0 < graphSliceAxial a b d := add_pos_of_pos_of_nonneg (add_pos ha hb)
    (mul_nonneg hb.le (sq_nonneg _))
  exact sub_le_self _ (div_nonneg (sq_nonneg _) hc.le)

theorem graphSliceSchur_ge_sub (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a+b-b*d^2 ≤ graphSliceSchur a b d := by
  have hc : 0 < graphSliceAxial a b d := add_pos_of_pos_of_nonneg (add_pos ha hb)
    (mul_nonneg hb.le (sq_nonneg _))
  have hbound : (b*d)^2 ≤ b*d^2 * graphSliceAxial a b d := by
    rw [show (b*d)^2 = (b*d^2)*b by ring]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb.le (sq_nonneg _))
    unfold graphSliceAxial
    nlinarith [mul_nonneg hb.le (sq_nonneg d)]
  exact sub_le_sub_left ((div_le_iff₀ hc).mpr hbound) _

theorem graphSliceSchur_pos (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < graphSliceSchur a b d := by
  have hc : 0 < graphSliceAxial a b d := add_pos_of_pos_of_nonneg (add_pos ha hb)
    (mul_nonneg hb.le (sq_nonneg _))
  have hbound : (b*d)^2 ≤ b * graphSliceAxial a b d := by
    unfold graphSliceAxial
    calc
      _ = b * (b * d^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (add_nonneg ha.le hb.le)) hb.le
  have hq := (div_le_iff₀ hc).mpr hbound
  unfold graphSliceSchur
  linarith

/-- The two slices have disjoint pointwise normalized aspect ranges once
the reflected cosine is at least 3/4 and the slope square is at most 1/16. -/
theorem graphSliceAspectSq_separated (c d : ℝ) (hc : 3/4 ≤ c) (hc' : c ≤ 1)
    (hd : d^2 ≤ 1/16) :
    graphSliceAspectSq 4 (3+c) d < 7/5 ∧ 7/5 < graphSliceAspectSq 2 (3-c) d := by
  have hplus : 0 < 3+c := by linarith
  have hminus : 0 < 3-c := by linarith
  have hp := graphSliceSchur_pos 4 (3+c) d (by norm_num) hplus
  have hm := graphSliceSchur_pos 2 (3-c) d (by norm_num) hminus
  have hps := graphSliceSchur_ge_sub 4 (3+c) d (by norm_num) hplus
  have hms := graphSliceSchur_le_sum 2 (3-c) d (by norm_num) hminus
  have hb : (3+c)*d^2 ≤ 1/4 := by
    calc
      _ ≤ (3+c)*(1/16) := mul_le_mul_of_nonneg_left hd hplus.le
      _ ≤ _ := by linarith
  have hpl : 15/2 ≤ graphSliceSchur 4 (3+c) d := by linarith
  constructor
  · unfold graphSliceAspectSq
    apply (div_lt_iff₀ hp).mpr
    linarith
  · unfold graphSliceAspectSq
    apply (lt_div_iff₀ hm).mpr
    linarith

end PeriodicAcoustic.Class97
