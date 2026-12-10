import PeriodicAcoustic.SignedHornerPacking

/-! Decode the absolute sum of a packed signed row by Euclidean division. -/

namespace PeriodicAcoustic

/-- Read the least significant digit in the centered residue range. -/
def balancedPackedDigit (B t : ℤ) : ℤ := (t + B/2) % B - B/2

/-- Remove the least significant centered digit. -/
def balancedPackedTail (B t : ℤ) : ℤ := (t + B/2) / B

def balancedPackedAbsSum (B : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, t => (balancedPackedDigit B t).natAbs + balancedPackedAbsSum B n (balancedPackedTail B t)

theorem balancedPackedDigit_cons (B x t : ℤ) (_hB : 0 < B)
    (hl : -(B/2) ≤ x) (hu : x < B/2) : balancedPackedDigit B (x+B*t) = x := by
  have hlo : 0 ≤ x+B/2 := by omega
  have hhi : x+B/2 < B := by omega
  rw [balancedPackedDigit, show x+B*t+B/2 = (x+B/2)+B*t by ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  ring

theorem balancedPackedTail_cons (B x t : ℤ) (hB : 0 < B)
    (hl : -(B/2) ≤ x) (hu : x < B/2) : balancedPackedTail B (x+B*t) = t := by
  have hlo : 0 ≤ x+B/2 := by omega
  have hhi : x+B/2 < B := by omega
  rw [balancedPackedTail, show x+B*t+B/2 = (x+B/2)+B*t by ring,
    Int.add_mul_ediv_left _ _ hB.ne', Int.ediv_eq_zero_of_lt hlo hhi, zero_add]

theorem balancedPackedAbsSum_list (B : ℤ) (hB : 0 < B) (terms : List ℤ)
    (small : ∀ x ∈ terms, -(B/2) ≤ x ∧ x < B/2) :
    balancedPackedAbsSum B terms.length (signedHornerPack B terms) =
      (terms.map Int.natAbs).sum := by
  induction terms with
  | nil => rfl
  | cons x xs ih =>
    have hx := small x (by simp)
    have hxs : ∀ t ∈ xs, -(B/2) ≤ t ∧ t < B/2 :=
      fun t ht => small t (List.mem_cons_of_mem _ ht)
    simp only [List.length_cons, signedHornerPack, balancedPackedAbsSum, List.map_cons, List.sum_cons]
    rw [balancedPackedDigit_cons B x _ hB hx.1 hx.2,
      balancedPackedTail_cons B x _ hB hx.1 hx.2, ih hxs]

theorem balancedPackedAbsSum_vec (B : ℤ) (hB : 0 < B) {n : ℕ} (f : Fin n → ℤ)
    (small : ∀ i, -(B/2) ≤ f i ∧ f i < B/2) :
    balancedPackedAbsSum B n (signedHornerPackFin B f) = ∑ i, (f i).natAbs := by
  have h := balancedPackedAbsSum_list B hB (List.ofFn f) (List.forall_mem_ofFn_iff.mpr small)
  simpa [signedHornerPackFin, List.map_ofFn, List.sum_ofFn] using h

end PeriodicAcoustic
