import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A rational residual checker for the diagonal periodic identity fibre.
All energies in this module are in units of 4π². Only the certificate has
27 entries. The eigenvalue equation is on the whole lattice. -/

namespace PeriodicAcoustic.ResidualPilot

open scoped BigOperators

abbrev Mode := Fin 3 → ℤ
noncomputable abbrev CoeffSpace := lp (fun _ : Mode => ℂ) 2
abbrev Trial := Fin 3 → Fin 3 → Fin 3 → ℚ

/-- Eigenvalue of the identity fibre at zero phase on Fourier mode n. -/
def shell (n : Mode) : ℤ := ∑ j, n j ^ 2

/-- This pointwise equation on ℓ² also places the vector in the maximal
domain of the diagonal operator, since its image equals s times the vector. -/
def Present (s : ℚ) : Prop :=
  ∃ u : CoeffSpace, u ≠ 0 ∧ ∀ n, (shell n : ℂ) * u n = (s : ℂ) * u n

def coord (i : Fin 3) : ℤ := (i.val : ℤ) - 1

def cubeShell (i j l : Fin 3) : ℤ := coord i ^ 2 + coord j ^ 2 + coord l ^ 2

/-- Low-mode mass lower bound at a=K=1. -/
def reserve (B : ℚ) : ℚ := 1 - 4 * B / 9

def residual (s : ℚ) (U : Trial) (i j l : Fin 3) : ℚ :=
  ((cubeShell i j l : ℚ) - s) * U i j l - 1

/-- R*R is diagonal here, so the 27 strict inequalities are exactly
positive definiteness of ηI - R*R. At A=I there are no outgoing shifts. -/
def check (B s : ℚ) (U : Trial) : Bool :=
  decide (0 ≤ s ∧ s ≤ B ∧ 0 < reserve B ∧
    ∀ i j l, residual s U i j l ^ 2 < reserve B)

def diagonalInverse (s : ℚ) : Trial :=
  fun i j l => (((cubeShell i j l : ℚ) - s))⁻¹

theorem mode_count : Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 := by decide
theorem half_reserve : reserve (1/2) = 7/9 := by norm_num [reserve]

private def encode (a : ℤ) : Fin 3 :=
  if a = -1 then 0 else if a = 0 then 1 else 2

private theorem coord_encode {a : ℤ} (hs : a^2 < 3) : coord (encode a) = a := by
  have low : -1 ≤ a := by
    by_contra! h
    have h' : a ≤ -2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -2-a by omega) (show 0 ≤ 2-a by omega)]
  have high : a ≤ 1 := by
    by_contra! h
    have h' : 2 ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]
  interval_cases a <;> decide

private theorem shell_in_cube {n : Mode} (hn : shell n < 3) :
    cubeShell (encode (n 0)) (encode (n 1)) (encode (n 2)) = shell n := by
  have each (j : Fin 3) : n j ^ 2 < 3 := by
    have h : n j ^ 2 ≤ shell n :=
      Finset.single_le_sum (f := fun i : Fin 3 => n i ^ 2)
        (fun i _ => sq_nonneg (n i)) (Finset.mem_univ j)
    omega
  simp [cubeShell, coord_encode (each 0), coord_encode (each 1),
    coord_encode (each 2), shell, Fin.sum_univ_three, add_assoc]

/-- A passing checker implies omission on the full identity fibre, including
the complement of the tested cube. -/
theorem check_sound {B s : ℚ} {U : Trial} (pass : check B s U = true) :
    ¬ Present s := by
  obtain ⟨hs, hB, hpos, hR⟩ := of_decide_eq_true pass
  rintro ⟨u, hu, equation⟩
  apply hu
  apply lp.ext
  funext n
  change u n = 0
  by_contra nonzero
  have hn : u n ≠ 0 := by simpa using nonzero
  have same : (shell n : ℂ) = (s : ℂ) := mul_right_cancel₀ hn (equation n)
  have hsq : (shell n : ℚ) = s := by exact_mod_cast same
  have tiny : (shell n : ℚ) < 3 := by
    unfold reserve at hpos
    linarith
  have ht : shell n < 3 := by exact_mod_cast tiny
  have hmode := shell_in_cube ht
  have eqs : (cubeShell (encode (n 0)) (encode (n 1)) (encode (n 2)) : ℚ) = s := by
    rw [hmode, hsq]
  have hbad := hR (encode (n 0)) (encode (n 1)) (encode (n 2))
  simp [residual, eqs] at hbad
  unfold reserve at hbad
  linarith

theorem half_passes : check (1/2) (1/2) (diagonalInverse (1/2)) = true := by
  apply decide_eq_true
  refine ⟨by norm_num, le_rfl, by norm_num [reserve], ?_⟩
  intro i j l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    norm_num [residual, diagonalInverse, reserve, cubeShell, coord]

theorem half_omitted : ¬ Present (1/2) := check_sound half_passes

def firstMode : Mode := ![1, 0, 0]

theorem one_present : Present 1 := by
  have h : shell firstMode = 1 := by decide
  let u : CoeffSpace := lp.single 2 firstMode (1 : ℂ)
  refine ⟨u, ?_, ?_⟩
  · intro hz
    have hz' := congrArg (fun v : CoeffSpace => v firstMode) hz
    simp [u] at hz'
  · intro n
    by_cases hn : n = firstMode
    · subst n
      simp [h]
    · have z : u n = 0 := lp.single_apply_ne _ _ _ hn
      simp [z]

theorem one_fails (U : Trial) : check 1 1 U = false := by
  cases h : check 1 1 U with
  | false => rfl
  | true => exact (check_sound h one_present).elim

theorem one_control : check 1 1 (diagonalInverse 1) = false := one_fails _

end PeriodicAcoustic.ResidualPilot
