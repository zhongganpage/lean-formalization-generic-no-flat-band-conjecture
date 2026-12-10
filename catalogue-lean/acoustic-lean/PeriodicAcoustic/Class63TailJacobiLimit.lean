import PeriodicAcoustic.Class63TailJacobiForms
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The finite Jacobi estimate passes to both full axial chains once
their diagonal and edge series converge. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class63

variable {H : Type*} [SeminormedAddCommGroup H]

theorem tailJacobiForm_eq_sums (n : ℕ) (x : ℝ) (u : ℕ → H) (pair : ℕ → ℝ) :
    tailJacobiForm x u pair n =
      (∑ k ∈ Finset.range (n+1), 2*(x+k)*‖u k‖^2)+
        ∑ k ∈ Finset.range n, 2*tailJacobiEdge (x+k)*pair k := by
  induction n generalizing x u pair with
  | zero => simp [tailJacobiForm]
  | succ n ih =>
    let d (k : ℕ) := 2*(x+k)*‖u k‖^2
    let a (k : ℕ) := 2*tailJacobiEdge (x+k)*pair k
    have hd (k : ℕ) : d (k+1) = 2*(x+1+k)*‖u (k+1)‖^2 := by
      dsimp [d]
      push_cast
      ring
    have ha (k : ℕ) : a (k+1) = 2*tailJacobiEdge (x+1+k)*pair (k+1) := by
      simp only [a,Nat.cast_succ]
      rw [show x+((k:ℝ)+1) = x+1+k by ring]
    have hD := Finset.sum_range_succ' d (n+1)
    have hA := Finset.sum_range_succ' a n
    simp only [hd,d,Nat.cast_zero,add_zero] at hD
    simp only [ha,a,Nat.cast_zero,add_zero] at hA
    rw [tailJacobiForm,ih,hD,hA]
    abel

theorem tailJacobiForm_tendsto (x : ℝ) (u : ℕ → H) (pair : ℕ → ℝ)
    (hDiag : Summable fun k : ℕ => 2*(x+k)*‖u k‖^2)
    (hEdge : Summable fun k : ℕ => 2*tailJacobiEdge (x+k)*pair k) :
    Tendsto (tailJacobiForm x u pair) atTop
      (𝓝 ((∑' k : ℕ, 2*(x+k)*‖u k‖^2)+(∑' k : ℕ, 2*tailJacobiEdge (x+k)*pair k))) := by
  have h := (hDiag.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
    hEdge.hasSum.tendsto_sum_nat
  simpa only [Function.comp_def,← tailJacobiForm_eq_sums] using h

/-- The complete two-chain form preserves the precise boundary reserve. -/
theorem tailJacobiInfiniteForms_ge_boundary (u v : ℕ → H) (p q : ℕ → ℝ)
    (hU : ∀ k, |p k| ≤ ‖u k‖*‖u (k+1)‖) (hV : ∀ k, |q k| ≤ ‖v k‖*‖v (k+1)‖)
    (hdU : Summable fun k : ℕ => 2*(5/4+k)*‖u k‖^2)
    (heU : Summable fun k : ℕ => 2*tailJacobiEdge (5/4+k)*p k)
    (hdV : Summable fun k : ℕ => 2*(7/4+k)*‖v k‖^2)
    (heV : Summable fun k : ℕ => 2*tailJacobiEdge (7/4+k)*q k) :
    (67/50 : ℝ)*‖u 0‖^2+(39/20 : ℝ)*‖v 0‖^2 ≤
      ((∑' k : ℕ, 2*(5/4+k)*‖u k‖^2)+(∑' k : ℕ, 2*tailJacobiEdge (5/4+k)*p k))+
      ((∑' k : ℕ, 2*(7/4+k)*‖v k‖^2)+(∑' k : ℕ, 2*tailJacobiEdge (7/4+k)*q k)) := by
  apply ge_of_tendsto ((tailJacobiForm_tendsto (5/4) u p hdU heU).add
    (tailJacobiForm_tendsto (7/4) v q hdV heV))
  exact Eventually.of_forall fun n => tailJacobiForms_ge_boundary n n u v p q hU hV

end PeriodicAcoustic.Class63
