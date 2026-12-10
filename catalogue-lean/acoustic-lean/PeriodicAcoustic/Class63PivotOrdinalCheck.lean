import Mathlib.Data.List.Nodup
import Init.Data.Nat.Bitwise.Lemmas

/-! An exact single-pass bitset check for finite pivot permutations. -/

namespace PeriodicAcoustic.Class63

def pivotOrderBitsCheck (n : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | j :: js, used =>
      decide (j < n) && ((!used.testBit j) && pivotOrderBitsCheck n js (used ||| 2^j))

theorem pivotOrderBitsCheck_sound (n : ℕ) (js : List ℕ) (used : ℕ)
    (h : pivotOrderBitsCheck n js used = true) :
    js.Nodup ∧ ∀ j ∈ js, j < n ∧ used.testBit j = false := by
  induction js generalizing used with
  | nil => simp
  | cons j js ih =>
    simp only [pivotOrderBitsCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hj,hFree,hTail⟩ := h
    have hjFree : used.testBit j = false := by
      cases hb : used.testBit j <;> simp [hb] at hFree ⊢
    obtain ⟨hNodup,hBounds⟩ := ih (used ||| 2^j) hTail
    refine ⟨List.nodup_cons.mpr ⟨?_,hNodup⟩,?_⟩
    · intro hjMem
      have hBit := (hBounds j hjMem).2
      rw [Nat.testBit_or,Nat.testBit_two_pow_self] at hBit
      simp at hBit
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨hj,hjFree⟩
      · have ⟨hK,hBit⟩ := hBounds k hk
        refine ⟨hK,?_⟩
        rw [Nat.testBit_or] at hBit
        cases hb : used.testBit k <;> simp [hb] at hBit ⊢

end PeriodicAcoustic.Class63
