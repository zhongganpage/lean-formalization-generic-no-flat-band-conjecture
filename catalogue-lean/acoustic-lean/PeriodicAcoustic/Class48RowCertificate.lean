import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! The exact rational boundary rows of the Class 48 signed comparison. -/

namespace PeriodicAcoustic.Class48

/-- The positive odd momentum on either half, in units of π. -/
def oddMomentum (n : ℕ) : ℚ := 2*n+1

/-- The same row weight on both axial halves. -/
def rowWeight : ℕ → ℚ
  | 0 => 945
  | 1 => 499
  | 2 => 369
  | 3 => 263
  | 4 => 204
  | 5 => 161
  | 6 => 134
  | 7 => 116
  | 8 => 105
  | _ => 100

theorem rowWeight_tail {n : ℕ} (hn : 9 ≤ n) : rowWeight n = 100 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk,Nat.add_comm]
  rfl

theorem rowWeight_pos (n : ℕ) : 0 < rowWeight n := by
  by_cases h : 9 ≤ n
  · rw [rowWeight_tail h]
    norm_num
  · have hn : n < 9 := by omega
    interval_cases n <;> norm_num [rowWeight]

/-- Magnitude of a crossing after dividing the signed form by τπ,
where h is the imaginary height in units of π. -/
def normalizedCrossingCost (h : ℚ) (n m : ℕ) (b : ℚ) : ℚ :=
  (h+oddMomentum n*oddMomentum m/h)*b

theorem normalizedCrossingCost_boundary :
    normalizedCrossingCost (3/2) 0 0 (9/40) = 39/80 ∧
    normalizedCrossingCost (3/2) 0 1 (11/50) = 77/100 ∧
    normalizedCrossingCost (3/2) 1 0 (11/50) = 77/100 := by
  norm_num [normalizedCrossingCost,oddMomentum]

theorem opposing_degreeTwo_rows {n m : ℕ} (h : n+m+1 ≤ 2) :
    (n = 0 ∧ m = 0) ∨ (n = 0 ∧ m = 1) ∨ (n = 1 ∧ m = 0) := by omega

/-- The lower row residual after multiplication by its positive weight.
The two guarded left neighbors encode the half-line boundary. -/
def weightedRowResidual (n : ℕ) : ℚ :=
  (19/10)*oddMomentum n*rowWeight n -
    (if n = 0 then (39/80)*rowWeight 0 else 0) -
    (if 1 ≤ n then (9/40)*(oddMomentum n+oddMomentum (n-1))*rowWeight (n-1) else 0) -
    (if 2 ≤ n then (11/50)*(oddMomentum n+oddMomentum (n-2))*rowWeight (n-2) else 0) -
    (9/40)*(oddMomentum n+oddMomentum (n+1))*rowWeight (n+1) -
    (11/50)*(oddMomentum n+oddMomentum (n+2))*rowWeight (n+2) -
    (if n ≤ 1 then (77/100)*rowWeight (1-n) else 0)

/-- The eleven exact integer margins reported in the source. -/
theorem weightedRowResidual_boundaryTable :
    List.ofFn (fun n : Fin 11 => 400*weightedRowResidual n - 4*oddMomentum n*rowWeight n) =
      [1981,3352,1212,5372,5464,236,4728,7792,3220,19528,75680] := by
  decide +kernel

/-- At row eleven every neighbor has the constant tail weight. -/
theorem weightedRowResidual_tail {n : ℕ} (hn : 11 ≤ n) :
    weightedRowResidual n = (3/25)*oddMomentum n*rowWeight n := by
  rw [weightedRowResidual,ite_eq_right (show n ≠ 0 by omega),ite_eq_left (show 1 ≤ n by omega),
    ite_eq_left (show 2 ≤ n by omega),ite_eq_right (show ¬ n ≤ 1 by omega)]
  rw [rowWeight_tail (show 9 ≤ n by omega),rowWeight_tail (show 9 ≤ n-1 by omega),
    rowWeight_tail (show 9 ≤ n-2 by omega),rowWeight_tail (show 9 ≤ n+1 by omega),
    rowWeight_tail (show 9 ≤ n+2 by omega)]
  simp only [oddMomentum,Nat.cast_add,Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_one,Nat.cast_ofNat]
  ring

/-- The strict lower margin holds on every axial row. -/
theorem weightedRowResidual_lower (n : ℕ) :
    oddMomentum n*rowWeight n/100 ≤ weightedRowResidual n := by
  by_cases h : 11 ≤ n
  · rw [weightedRowResidual_tail h]
    have hprod : 0 ≤ oddMomentum n*rowWeight n :=
      mul_nonneg (by unfold oddMomentum; positivity) (rowWeight_pos n).le
    linarith only [hprod]
  · have hn : n < 11 := by omega
    interval_cases n <;> norm_num [weightedRowResidual,oddMomentum,rowWeight]

end PeriodicAcoustic.Class48
