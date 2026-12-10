import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact backward Schur bounds for the two dominant axial Jacobi tails. -/

noncomputable section

namespace PeriodicAcoustic.Class63

def tailPivotBarrier (x : ℝ) : ℝ := (119/100)*x-13/100

def tailJacobiEdge (x : ℝ) : ℝ := (49/100)*(2*x+1)

/-- The first Schur pivot with a finite Dirichlet terminal at x+n. -/
def tailJacobiPivot (x : ℝ) : ℕ → ℝ
  | 0 => 2*x
  | n+1 => 2*x-(tailJacobiEdge x)^2/tailJacobiPivot (x+1) n

theorem tailPivotBarrier_pos {x : ℝ} (hx : (7/4 : ℝ) ≤ x) :
    0 < tailPivotBarrier x := by
  unfold tailPivotBarrier
  linarith only [hx]

theorem tailPivotBarrier_residual (x : ℝ) :
    (2*x-tailPivotBarrier x)*tailPivotBarrier (x+1)-(tailJacobiEdge x)^2 =
      (35/10000)*x^2+(529/10000)*x-1023/10000 := by
  unfold tailPivotBarrier tailJacobiEdge
  ring

theorem tailPivotBarrier_residual_pos {x : ℝ} (hx : (7/4 : ℝ) ≤ x) :
    0 < (2*x-tailPivotBarrier x)*tailPivotBarrier (x+1)-(tailJacobiEdge x)^2 := by
  rw [tailPivotBarrier_residual]
  have hq : (7/4 : ℝ)^2 ≤ x^2 :=
    (sq_le_sq₀ (by norm_num) (le_trans (by norm_num) hx)).mpr hx
  nlinarith only [hq,hx]

theorem tailPivotBarrier_step {x d : ℝ} (hx : (7/4 : ℝ) ≤ x)
    (hd : tailPivotBarrier (x+1) ≤ d) :
    tailPivotBarrier x < 2*x-(tailJacobiEdge x)^2/d := by
  have hpos := tailPivotBarrier_pos (show (7/4 : ℝ) ≤ x+1 by linarith only [hx])
  have hdiv : (tailJacobiEdge x)^2/d ≤ (tailJacobiEdge x)^2/tailPivotBarrier (x+1) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hpos hd
  have hstep : (tailJacobiEdge x)^2/tailPivotBarrier (x+1) < 2*x-tailPivotBarrier x :=
    (div_lt_iff₀ hpos).mpr (by linarith only [tailPivotBarrier_residual_pos hx])
  linarith only [hdiv,hstep]

/-- Every finite terminal gives the same lower barrier on the entire
part of either axial chain with x ≥ 7/4. -/
theorem tailJacobiPivot_ge_barrier (n : ℕ) {x : ℝ} (hx : (7/4 : ℝ) ≤ x) :
    tailPivotBarrier x ≤ tailJacobiPivot x n := by
  induction n generalizing x with
  | zero =>
    change (119/100 : ℝ)*x-13/100 ≤ 2*x
    linarith only [hx]
  | succ n ih =>
    exact (tailPivotBarrier_step hx (ih (by linarith only [hx]))).le

/-- The two source boundary pivot bounds hold at every finite
Dirichlet terminal. -/
theorem tailJacobiPivot_boundary (n : ℕ) :
    (67/50 : ℝ) < tailJacobiPivot (5/4) n ∧
      (39/20 : ℝ) < tailJacobiPivot (7/4) n := by
  constructor
  · cases n with
    | zero => norm_num [tailJacobiPivot]
    | succ n =>
      have hP := tailJacobiPivot_ge_barrier n (x := 5/4+1) (by norm_num)
      have hPos := tailPivotBarrier_pos (show (7/4 : ℝ) ≤ 5/4+1 by norm_num)
      have h := div_le_div_of_nonneg_left (sq_nonneg (tailJacobiEdge (5/4))) hPos hP
      unfold tailPivotBarrier tailJacobiEdge at h
      norm_num at h
      simp only [tailJacobiPivot,tailJacobiEdge]
      norm_num
      linarith only [h]
  · have h := tailJacobiPivot_ge_barrier n (x := 7/4) (by norm_num)
    unfold tailPivotBarrier at h
    linarith only [h]

end PeriodicAcoustic.Class63
