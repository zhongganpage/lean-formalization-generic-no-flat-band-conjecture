import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! Integer Horner packing for little-endian lists and finite vectors. -/

open scoped BigOperators

namespace PeriodicAcoustic

/-- The list head is the constant coefficient. -/
def signedHornerPack (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: xs => a + B * signedHornerPack B xs

/-- A nonzero quotient cannot cancel a first digit of absolute value
strictly less than the positive base. -/
theorem signedHornerPack_zero_forall (B : ℤ) (hB : 0 < B) (xs : List ℤ)
    (hsmall : ∀ a ∈ xs, |a| < B) (hzero : signedHornerPack B xs = 0) :
    ∀ a ∈ xs, a = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change a + B * signedHornerPack B xs = 0 at hzero
    have ha : a = -(B * signedHornerPack B xs) := eq_neg_of_add_eq_zero_left hzero
    have htail : signedHornerPack B xs = 0 := by
      by_contra hn
      have hp : 1 ≤ |signedHornerPack B xs| := by
        have := abs_pos.mpr hn
        omega
      have hlarge := mul_le_mul_of_nonneg_left hp hB.le
      rw [mul_one] at hlarge
      have habs : |a| = B * |signedHornerPack B xs| := by
        rw [ha, abs_neg, abs_mul, abs_of_pos hB]
      exact (not_le_of_gt (hsmall a (by simp))) (habs.symm ▸ hlarge)
    have ha₀ : a = 0 := by rw [ha, htail, mul_zero, neg_zero]
    have hxs := ih (fun b hb => hsmall b (List.mem_cons_of_mem _ hb)) htail
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha₀
    · exact hxs b hb

def signedHornerPackFin {n : ℕ} (B : ℤ) (f : Fin n → ℤ) : ℤ :=
  signedHornerPack B (List.ofFn f)

theorem signedHornerPackFin_eq_sum {n : ℕ} (B : ℤ) (f : Fin n → ℤ) :
    signedHornerPackFin B f = ∑ i, f i * B ^ i.val := by
  induction n with
  | zero => simp [signedHornerPackFin, signedHornerPack]
  | succ n ih =>
    have htail := ih (fun i : Fin n => f i.succ)
    simp only [signedHornerPackFin] at htail ⊢
    rw [List.ofFn_succ, signedHornerPack, htail, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem signedHornerPackFin_zero_forall {n : ℕ} (B : ℤ) (hB : 0 < B) (f : Fin n → ℤ)
    (hsmall : ∀ i, |f i| < B) (hzero : signedHornerPackFin B f = 0) : ∀ i, f i = 0 := by
  have hlist : ∀ a ∈ List.ofFn f, |a| < B := (List.forall_mem_ofFn_iff).2 hsmall
  exact (List.forall_mem_ofFn_iff).1 (signedHornerPack_zero_forall B hB _ hlist hzero)

theorem signedHornerPackFin_eq_of_difference_bound {n : ℕ} (B : ℤ) (hB : 0 < B)
    (f g : Fin n → ℤ) (hsmall : ∀ i, |f i - g i| < B)
    (hpack : signedHornerPackFin B f = signedHornerPackFin B g) : f = g := by
  have hsub : signedHornerPackFin B (fun i => f i - g i) =
      signedHornerPackFin B f - signedHornerPackFin B g := by
    simp only [signedHornerPackFin_eq_sum, sub_mul, Finset.sum_sub_distrib]
  have hzero : signedHornerPackFin B (fun i => f i - g i) = 0 := by rw [hsub, hpack, sub_self]
  funext i
  exact sub_eq_zero.mp (signedHornerPackFin_zero_forall B hB _ hsmall hzero i)

theorem signed_power_sum_zero_forall {n : ℕ} (B : ℤ) (hB : 0 < B) (f : Fin n → ℤ)
    (hsmall : ∀ i, |f i| < B) (hzero : ∑ i, f i * B ^ i.val = 0) : ∀ i, f i = 0 :=
  signedHornerPackFin_zero_forall B hB f hsmall ((signedHornerPackFin_eq_sum B f).trans hzero)

end PeriodicAcoustic

