import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Exact signed dimensions of the reversing matrix in the sharp example. -/

noncomputable section

namespace PeriodicAcoustic.Remark149

/-- The eigenspace of the coordinate reversal with eigenvalue e. -/
def reverseEigenspace (n : ℕ) (e : ℂ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ i, v i.rev = e * v i}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i
    change u i.rev + v i.rev = e * (u i + v i)
    rw [hu i, hv i, mul_add]
  smul_mem' := by
    intro c v hv i
    change c * v i.rev = e * (c * v i)
    rw [hv i]
    ring

private theorem reverse_val {κ : ℕ} (i : Fin (2*κ+1)) :
    (i.rev : ℕ) = 2*κ - i := by
  change 2*κ+1 - ((i : ℕ)+1) = _
  omega

private def lowPlus (κ : ℕ) (i : Fin (κ+1)) : Fin (2*κ+1) :=
  ⟨i, by omega⟩

private def lowMinus (κ : ℕ) (i : Fin κ) : Fin (2*κ+1) :=
  ⟨i, by omega⟩

private def foldedIndex (κ : ℕ) (i : Fin (2*κ+1)) : Fin (κ+1) :=
  ⟨min (i : ℕ) (i.rev : ℕ), by
    have h := reverse_val i
    omega⟩

private theorem foldedIndex_rev (κ : ℕ) (i : Fin (2*κ+1)) :
    foldedIndex κ i.rev = foldedIndex κ i := by
  apply Fin.ext
  change min (i.rev : ℕ) (i.rev.rev : ℕ) = min (i : ℕ) (i.rev : ℕ)
  simp [min_comm]

private def plusEquiv (κ : ℕ) :
    reverseEigenspace (2*κ+1) 1 ≃ₗ[ℂ] (Fin (κ+1) → ℂ) where
  toFun v := fun i => v.val (lowPlus κ i)
  invFun g := ⟨fun i => g (foldedIndex κ i), fun i => by
    change g (foldedIndex κ i.rev) = 1 * g (foldedIndex κ i)
    rw [foldedIndex_rev, one_mul]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    change v.val (lowPlus κ (foldedIndex κ i)) = v.val i
    by_cases h : (i : ℕ) ≤ (i.rev : ℕ)
    · have hidx : lowPlus κ (foldedIndex κ i) = i := by
        apply Fin.ext
        exact min_eq_left h
      rw [hidx]
    · have hidx : lowPlus κ (foldedIndex κ i) = i.rev := by
        apply Fin.ext
        exact min_eq_right (le_of_lt (lt_of_not_ge h))
      rw [hidx]
      simpa only [one_mul] using v.property i
  right_inv g := by
    funext i
    have hidx : foldedIndex κ (lowPlus κ i) = i := by
      apply Fin.ext
      change min (i : ℕ) ((lowPlus κ i).rev : ℕ) = (i : ℕ)
      apply min_eq_left
      have rev := reverse_val (lowPlus κ i)
      change ((lowPlus κ i).rev : ℕ) = 2*κ - (i : ℕ) at rev
      omega
    change g (foldedIndex κ (lowPlus κ i)) = g i
    rw [hidx]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def antiExtension (κ : ℕ) (g : Fin κ → ℂ) (i : Fin (2*κ+1)) : ℂ :=
  if hi : (i : ℕ) < κ then g ⟨i, hi⟩
  else if hr : (i.rev : ℕ) < κ then -g ⟨i.rev, hr⟩ else 0

private theorem antiExtension_eigen (κ : ℕ) (g : Fin κ → ℂ) (i : Fin (2*κ+1)) :
    antiExtension κ g i.rev = (-1 : ℂ) * antiExtension κ g i := by
  have hrev := reverse_val i
  by_cases hi : (i : ℕ) < κ <;> by_cases hr : (i.rev : ℕ) < κ
  · omega
  · simp only [antiExtension, Fin.rev_rev, dite_eq_left hi, dite_eq_right hr, neg_one_mul]
  · simp only [antiExtension, Fin.rev_rev, dite_eq_right hi, dite_eq_left hr, neg_one_mul, neg_neg]
  · simp only [antiExtension, Fin.rev_rev, dite_eq_right hi, dite_eq_right hr, mul_zero]

private def minusEquiv (κ : ℕ) :
    reverseEigenspace (2*κ+1) (-1) ≃ₗ[ℂ] (Fin κ → ℂ) where
  toFun v := fun i => v.val (lowMinus κ i)
  invFun g := ⟨antiExtension κ g, antiExtension_eigen κ g⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    change antiExtension κ (fun j => v.val (lowMinus κ j)) i = v.val i
    have hv : v.val i.rev = (-1 : ℂ) * v.val i := v.property i
    by_cases hi : (i : ℕ) < κ
    · rw [antiExtension, dite_eq_left hi]
      rfl
    · by_cases hr : (i.rev : ℕ) < κ
      · rw [antiExtension, dite_eq_right hi, dite_eq_left hr]
        change -v.val i.rev = v.val i
        simp [hv]
      · have hrev := reverse_val i
        have heq : i.rev = i := Fin.ext (by omega)
        rw [heq] at hv
        rw [antiExtension, dite_eq_right hi, dite_eq_right hr]
        linear_combination (-1/2 : ℂ) * hv
  right_inv g := by
    funext i
    change antiExtension κ g (lowMinus κ i) = g i
    rw [antiExtension, dite_eq_left (show (lowMinus κ i : ℕ) < κ from i.isLt)]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A symmetric reversal vector has one free coordinate per pair plus the
central coordinate. An antisymmetric vector has one per pair. -/
theorem reverseEigenspace_dimensions (κ : ℕ) :
    Module.finrank ℂ (reverseEigenspace (2*κ+1) 1) = κ+1 ∧
      Module.finrank ℂ (reverseEigenspace (2*κ+1) (-1)) = κ := by
  exact ⟨(plusEquiv κ).finrank_eq.trans (by simp),
    (minusEquiv κ).finrank_eq.trans (by simp)⟩

end PeriodicAcoustic.Remark149
