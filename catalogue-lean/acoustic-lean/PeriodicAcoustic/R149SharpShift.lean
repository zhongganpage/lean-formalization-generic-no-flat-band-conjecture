import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-! Sharpness of the last moment in the finite cyclic test. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix ComplexConjugate

namespace PeriodicAcoustic.Remark149

def reversingMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j = i.rev then 1 else 0

def advancingShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (j : ℕ)+1 = (i : ℕ) then 1 else 0

def coordinatePulse (n m : ℕ) : Fin n → ℂ :=
  fun i => if (i : ℕ) = m then 1 else 0

theorem reversingMatrix_mulVec (n : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    (reversingMatrix n *ᵥ v) i = v i.rev := by
  simp [Matrix.mulVec, dotProduct, reversingMatrix, ite_mul]

theorem reversingMatrix_mul (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (reversingMatrix n * A) i j = A i.rev j := by
  simp [Matrix.mul_apply, reversingMatrix, ite_mul]

theorem reversingMatrix_hermitian (n : ℕ) : (reversingMatrix n).IsHermitian := by
  ext i j
  change star (reversingMatrix n j i) = reversingMatrix n i j
  have h : i = j.rev ↔ j = i.rev := by
    constructor <;> intro h
    · simp [h]
    · simp [h]
  simp [reversingMatrix, h, apply_ite]

theorem reversingMatrix_sq (n : ℕ) : reversingMatrix n * reversingMatrix n = 1 := by
  ext i j
  rw [reversingMatrix_mul]
  simp [reversingMatrix, Matrix.one_apply, eq_comm]

theorem reversingMatrix_mul_advancingShift (n : ℕ) (i j : Fin n) :
    (reversingMatrix n * advancingShift n) i j =
      if (i : ℕ) + (j : ℕ) + 2 = n then 1 else 0 := by
  rw [reversingMatrix_mul]
  change (if (j : ℕ) + 1 = (i.rev : ℕ) then (1 : ℂ) else 0) = _
  have hi := i.isLt
  have hr : (i.rev : ℕ) = n - ((i : ℕ)+1) := rfl
  rw [hr]
  have h : (j : ℕ) + 1 = n - ((i : ℕ)+1) ↔ (i : ℕ) + (j : ℕ) + 2 = n := by omega
  simp only [h]

theorem reversingShift_hermitian (n : ℕ) :
    (reversingMatrix n * advancingShift n).IsHermitian := by
  ext i j
  change star ((reversingMatrix n * advancingShift n) j i) = _
  rw [reversingMatrix_mul_advancingShift, reversingMatrix_mul_advancingShift,
    Nat.add_comm (j : ℕ) (i : ℕ)]
  split_ifs <;> simp

theorem advancingShift_pulse (n m : ℕ) :
    advancingShift n *ᵥ coordinatePulse n m = coordinatePulse n (m+1) := by
  funext i
  by_cases hi : (i : ℕ) = 0
  · simp [mulVec, dotProduct, advancingShift, coordinatePulse, hi]
  · let j₀ : Fin n := ⟨(i : ℕ)-1, by omega⟩
    have hj₀ : (j₀ : ℕ)+1 = (i : ℕ) := by dsimp [j₀]; omega
    change (∑ j, advancingShift n i j * coordinatePulse n m j) = _
    rw [Finset.sum_eq_single j₀]
    · have h : (j₀ : ℕ) = m ↔ (i : ℕ) = m+1 := by omega
      simp [advancingShift, coordinatePulse, hj₀, h]
    · intro j _ hj
      have hne : (j : ℕ)+1 ≠ (i : ℕ) := by
        intro h
        apply hj
        apply Fin.ext
        omega
      simp [advancingShift, hne]
    · simp

theorem advancingShift_pow_initial_pulse (n m : ℕ) :
    advancingShift n ^ m *ᵥ coordinatePulse n 0 = coordinatePulse n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, advancingShift_pulse]

/-- The initial vector is the first standard basis vector. Evaluating the
output at zero gives exactly its row pairing with that vector. -/
def sharpMoment (κ j : ℕ) : ℂ :=
  let n := 2*κ+1
  (reversingMatrix n *ᵥ (advancingShift n ^ j *ᵥ coordinatePulse n 0)) 0

theorem sharpMoment_eq (κ j : ℕ) :
    sharpMoment κ j = if j = 2*κ then 1 else 0 := by
  change (reversingMatrix (2*κ+1) *ᵥ
    (advancingShift (2*κ+1) ^ j *ᵥ coordinatePulse (2*κ+1) 0)) 0 = _
  rw [advancingShift_pow_initial_pulse, reversingMatrix_mulVec]
  simp [coordinatePulse, eq_comm]

theorem sharpMoment_first_nonzero (κ : ℕ) :
    (∀ j < 2*κ, sharpMoment κ j = 0) ∧ sharpMoment κ (2*κ) = 1 := by
  exact ⟨fun j hj => by simp [sharpMoment_eq, hj.ne], by simp [sharpMoment_eq]⟩

end PeriodicAcoustic.Remark149
