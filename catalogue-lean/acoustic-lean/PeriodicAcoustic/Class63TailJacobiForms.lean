import PeriodicAcoustic.Class63TailJacobiPivots
import Mathlib.Analysis.Normed.Group.Basic

/-! Finite forms for the two step-two chains in the signed axial tail. -/

noncomputable section

namespace PeriodicAcoustic.Class63

variable {H : Type*} [SeminormedAddCommGroup H]

/-- A chain with a Dirichlet terminal after `n+1` vertices. The real
pairing on each edge can include a different unitary character. -/
def tailJacobiForm (x : ℝ) (u : ℕ → H) (pair : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2*x*‖u 0‖^2
  | n+1 => 2*x*‖u 0‖^2+2*tailJacobiEdge x*pair 0+
      tailJacobiForm (x+1) (fun k => u (k+1)) (fun k => pair (k+1)) n

private theorem tailJacobiPivot_pos_of_boundary (n : ℕ) {x : ℝ}
    (hx : (7/4 : ℝ) ≤ x) : 0 < tailJacobiPivot x n :=
  (tailPivotBarrier_pos hx).trans_le (tailJacobiPivot_ge_barrier n hx)

/-- The scalar pivot estimates apply to vector-valued chain entries
with arbitrary edge pairings bounded by Cauchy–Schwarz. -/
theorem tailJacobiForm_ge_pivot (n : ℕ) (x : ℝ) (hx : (5/4 : ℝ) ≤ x)
    (u : ℕ → H) (pair : ℕ → ℝ)
    (hpair : ∀ k, |pair k| ≤ ‖u k‖*‖u (k+1)‖) :
    tailJacobiPivot x n*‖u 0‖^2 ≤ tailJacobiForm x u pair n := by
  induction n generalizing x u pair with
  | zero => rfl
  | succ n ih =>
    let a := tailJacobiEdge x
    let d := tailJacobiPivot (x+1) n
    let r := ‖u 0‖
    let s := ‖u 1‖
    have ha : 0 ≤ a := by
      dsimp [a,tailJacobiEdge]
      linarith only [hx]
    have hd : 0 < d := tailJacobiPivot_pos_of_boundary n (by linarith only [hx])
    have ht : d*s^2 ≤ tailJacobiForm (x+1) (fun k => u (k+1)) (fun k => pair (k+1)) n :=
      ih (x+1) (by linarith only [hx]) _ _ (fun k => hpair (k+1))
    have he : -(r*s) ≤ pair 0 := (abs_le.mp (hpair 0)).1
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*a by positivity)
    have hs : 0 ≤ d*s^2-2*a*(r*s)+(a^2/d)*r^2 := by
      have h : d*s^2-2*a*(r*s)+(a^2/d)*r^2 = d*(s-a/d*r)^2 := by
        field_simp [hd.ne']
        ring
      rw [h]
      positivity
    change (2*x-a^2/d)*r^2 ≤ 2*x*r^2+2*a*pair 0+
      tailJacobiForm (x+1) (fun k => u (k+1)) (fun k => pair (k+1)) n
    linarith only [ht,he',hs]

/-- Exact trace weights for the two positive chains, also applicable
to their reflected negative chains after reversing the sign. -/
theorem tailJacobiForms_ge_boundary (n m : ℕ) (u v : ℕ → H) (pairU pairV : ℕ → ℝ)
    (hU : ∀ k, |pairU k| ≤ ‖u k‖*‖u (k+1)‖)
    (hV : ∀ k, |pairV k| ≤ ‖v k‖*‖v (k+1)‖) :
    (67/50 : ℝ)*‖u 0‖^2+(39/20 : ℝ)*‖v 0‖^2 ≤
      tailJacobiForm (5/4) u pairU n+tailJacobiForm (7/4) v pairV m := by
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (tailJacobiPivot_boundary n).1.le (sq_nonneg _)).trans
      (tailJacobiForm_ge_pivot n (5/4) le_rfl u pairU hU)
  · exact (mul_le_mul_of_nonneg_right (tailJacobiPivot_boundary m).2.le (sq_nonneg _)).trans
      (tailJacobiForm_ge_pivot m (7/4) (by norm_num) v pairV hV)

end PeriodicAcoustic.Class63
