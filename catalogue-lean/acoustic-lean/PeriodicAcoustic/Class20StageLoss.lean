import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Module

/-! The exact residual recurrence pays only for the transformations
after each local truncation error. -/

noncomputable section

open Finset
open scoped BigOperators

namespace PeriodicAcoustic.Class20

theorem relativeResidual_le_of_stageErrors
    (r σ a : ℕ → ℝ) (N : ℕ) {h C aMin : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hZero : r 0 = 0)
    (hStep : ∀ j < N, r (j+1) ≤ Real.exp (σ j/h) * r j + C * Real.exp (-a j/h))
    (hTail : ∀ j < N, ∑ k ∈ Ico (j+1) N, σ k ≤ a j/2)
    (hMin : ∀ j < N, aMin ≤ a j) :
    r N ≤ (N : ℝ) * C * Real.exp (-aMin/(2*h)) := by
  let S (j : ℕ) := ∑ k ∈ Ico j N, σ k
  let W (j : ℕ) := Real.exp (S j/h)
  let e := C * Real.exp (-aMin/(2*h))
  have hWeight (j : ℕ) (hj : j < N) : W j = Real.exp (σ j/h) * W (j+1) := by
    have hSplit : S j = σ j + S (j+1) := by
      unfold S
      rw [sum_eq_sum_Ico_succ_bot hj]
    unfold W
    rw [hSplit, add_div, Real.exp_add]
  have hErr (j : ℕ) (hj : j < N) :
      C * Real.exp (-a j/h) * W (j+1) ≤ e := by
    unfold W e
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [Real.exp_le_exp, ← add_div]
    have hT : S (j+1) ≤ a j/2 := hTail j hj
    have hA : -a j + S (j+1) ≤ -aMin/2 := by linarith only [hT, hMin j hj]
    simpa only [div_div] using div_le_div_of_nonneg_right hA hh.le
  have hBound (j : ℕ) : j ≤ N → r j * W j ≤ (j : ℝ) * e := by
    induction j with
    | zero =>
        intro _
        simp [hZero]
    | succ j ih =>
        intro hjN
        have hj : j < N := hjN
        calc
          r (j+1) * W (j+1) ≤
              (Real.exp (σ j/h) * r j + C * Real.exp (-a j/h)) * W (j+1) :=
            mul_le_mul_of_nonneg_right (hStep j hj) (Real.exp_pos _).le
          _ = r j * W j + C * Real.exp (-a j/h) * W (j+1) := by
            rw [hWeight j hj]
            ring
          _ ≤ (j : ℝ)*e + e := add_le_add (ih hj.le) (hErr j hj)
          _ = ((j+1 : ℕ) : ℝ)*e := by push_cast; ring
  have hWN : W N = 1 := by simp [W,S]
  have hN := hBound N le_rfl
  rw [hWN, mul_one] at hN
  simpa only [e, mul_assoc] using hN

/-- A nonzero initial relative setup error pays all later transformations. -/
theorem relativeResidual_le_of_initial_and_stageErrors
    (r σ a : ℕ → ℝ) (N : ℕ) {h C aMin : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hStep : ∀ j < N, r (j+1) ≤ Real.exp (σ j/h) * r j + C * Real.exp (-a j/h))
    (hTail : ∀ j < N, ∑ k ∈ Ico (j+1) N, σ k ≤ a j/2)
    (hMin : ∀ j < N, aMin ≤ a j) :
    r N ≤ Real.exp ((∑ k ∈ range N, σ k)/h) * r 0 +
      (N : ℝ) * C * Real.exp (-aMin/(2*h)) := by
  let w (j : ℕ) := Real.exp ((∑ k ∈ range j, σ k)/h) * r 0
  have hw (j : ℕ) : w (j+1) = Real.exp (σ j/h) * w j := by
    unfold w
    rw [sum_range_succ, add_div, Real.exp_add]
    ring
  let R (j : ℕ) := r j - w j
  have h0 : R 0 = 0 := by simp [R,w]
  have hR (j : ℕ) (hj : j < N) :
      R (j+1) ≤ Real.exp (σ j/h) * R j + C * Real.exp (-a j/h) := by
    unfold R
    rw [hw, mul_sub]
    linarith only [hStep j hj]
  have hFinal := relativeResidual_le_of_stageErrors R σ a N hh hC h0 hR hTail hMin
  unfold R w at hFinal
  linarith only [hFinal]

end PeriodicAcoustic.Class20
