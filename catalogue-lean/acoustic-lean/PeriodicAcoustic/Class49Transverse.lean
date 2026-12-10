import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases

/-! Exact Fourier data for the Class 49 transverse comparison at the
antiperiodic square corner. The integer stencil below is ten times the
potential divided by π². A positive lattice test gives a direct lower
bound without estimating a Schur complement. -/

open Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class49.Transverse

abbrev Pair := ℤ × ℤ

def stencil (m n : Pair) : ℤ :=
  if m = n then 6
  else if m = n+(1,0) ∨ m = n-(1,0) then -2
  else if m = n+(1,1) ∨ m = n-(1,1) then -1
  else 0

def ground : Fin 4 → Pair := ![(-1,-1),(-1,0),(0,-1),(0,0)]

def outer : Fin 8 → Pair := ![(-2,-2),(-2,-1),(-2,0),(-1,-2),(0,1),(1,-1),(1,0),(1,1)]

def compression : Matrix (Fin 4) (Fin 4) ℤ := fun i j => stencil (ground i) (ground j)

def coupling : Matrix (Fin 8) (Fin 4) ℤ := fun i j => stencil (outer i) (ground j)

theorem compression_value : compression = !![6,0,-2,-1; 0,6,0,-2; -2,0,6,0; -1,-2,0,6] := by
  decide +kernel

theorem gram_value : couplingᵀ * coupling = !![5,2,0,0; 2,6,0,0; 0,0,6,2; 0,0,2,5] := by
  decide +kernel

/-- Every nonzero outgoing row is included in the four ground and eight
outer labels used above. -/
theorem outgoing_complete (m : Pair) (j : Fin 4) (h : stencil m (ground j) ≠ 0) :
    (∃ i, ground i = m) ∨ (∃ i, outer i = m) := by
  have possible (n : Pair) (hn : stencil m n ≠ 0) :
      m ∈ ([n,n+(1,0),n-(1,0),n+(1,1),n-(1,1)] : List Pair) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold stencil at hn
    split at hn <;> try tauto
    split at hn <;> try tauto
    split at hn <;> tauto
  have hfin : ∀ i : Fin 4, ∀ a ∈ ([ground i,ground i+(1,0),ground i-(1,0),
      ground i+(1,1),ground i-(1,1)] : List Pair), (∃ t, ground t = a) ∨ (∃ t, outer t = a) := by
    decide +kernel
  exact hfin j m (possible _ h)

private def inBox (x y : ℤ) : Prop := -2 ≤ x ∧ x ≤ 1 ∧ -2 ≤ y ∧ y ≤ 1

private instance (x y : ℤ) : Decidable (inBox x y) := by unfold inBox; infer_instance

private def table : Matrix (Fin 4) (Fin 4) ℤ :=
  !![37,197,112,1; 58,5769,4543,5; 5,4543,5769,58; 1,112,197,37]

def weight (x y : ℤ) : ℤ := if inBox x y then
  table (Fin.ofNat 4 (x+2).toNat) (Fin.ofNat 4 (y+2).toNat) else 10

theorem weight_bounds (x y : ℤ) : 1 ≤ weight x y ∧ weight x y ≤ 5769 := by
  have h (i j : Fin 4) : 1 ≤ table i j ∧ table i j ≤ 5769 := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  unfold weight
  split <;> first | apply h | decide

def rowTest (x y : ℤ) : Prop := 467 * weight x y ≤
  (200*((2*x+1)^2+(2*y+1)^2)+120)*weight x y -
    40*(weight (x+1) y + weight (x-1) y) - 20*(weight (x+1) (y+1) + weight (x-1) (y-1))

private instance (x y : ℤ) : Decidable (rowTest x y) := by unfold rowTest; infer_instance

/-- All positive-weight row comparisons, including every exterior label.
Only a six-by-six box has to be enumerated. -/
theorem row_passes (x y : ℤ) : rowTest x y := by
  by_cases h : -3 ≤ x ∧ x ≤ 2 ∧ -3 ≤ y ∧ y ≤ 2
  · have tab : ∀ i j : Fin 6, rowTest ((i:ℤ)-3) ((j:ℤ)-3) := by decide +kernel
    let i : Fin 6 := ⟨(x+3).toNat, by omega⟩
    let j : Fin 6 := ⟨(y+3).toNat, by omega⟩
    convert tab i j using 1 <;> dsimp [i,j] <;> omega
  · have away (a b : ℤ) (ha : x-1 ≤ a ∧ a ≤ x+1) (hb : y-1 ≤ b ∧ b ≤ y+1) :
        weight a b = 10 := ite_eq_right (show ¬ inBox a b by unfold inBox; omega)
    have odd (v : ℤ) : 1 ≤ (2*v+1)^2 := by
      have hp := sq_pos_of_ne_zero (show 2*v+1 ≠ 0 by omega)
      omega
    have big (v : ℤ) (hv : v < -3 ∨ 2 < v) : 9 ≤ (2*v+1)^2 := by
      rcases hv with hv|hv
      · nlinarith only [mul_nonneg (show 0 ≤ -(2*v+1)-3 by omega) (show 0 ≤ -(2*v+1)+3 by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ (2*v+1)-3 by omega) (show 0 ≤ (2*v+1)+3 by omega)]
    unfold rowTest
    rw [away x y (by omega) (by omega), away (x+1) y (by omega) (by omega),
      away (x-1) y (by omega) (by omega), away (x+1) (y+1) (by omega) (by omega),
      away (x-1) (y-1) (by omega) (by omega)]
    rcases (show (x < -3 ∨ 2 < x) ∨ (y < -3 ∨ 2 < y) by omega) with hx | hy
    · linarith only [big x hx, odd y]
    · linarith only [big y hy, odd x]

end PeriodicAcoustic.Class49.Transverse
