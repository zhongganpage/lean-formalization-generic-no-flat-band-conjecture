import Mathlib.Data.Nat.Find

/-! Search through natural-number codes without making the runtime stack
proportional to the number of rejected codes. -/

namespace PeriodicAcoustic

private def scanPassingCodes (pass : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel+1, start => if pass start then some start else scanPassingCodes pass fuel (start+1)

private theorem scanPassingCodes_sound (pass : ℕ → Bool) (fuel start m : ℕ)
    (h : scanPassingCodes pass fuel start = some m) : pass m = true := by
  induction fuel generalizing start with
  | zero => simp [scanPassingCodes] at h
  | succ fuel ih =>
    rw [scanPassingCodes] at h
    split at h
    · obtain rfl := Option.some.inj h
      assumption
    · exact ih _ h

private theorem scanPassingCodes_succeeds (pass : ℕ → Bool) (fuel start m : ℕ)
    (hstart : start ≤ m) (hfuel : m < start+fuel) (hm : pass m = true) :
    (scanPassingCodes pass fuel start).isSome := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    rw [scanPassingCodes]
    split
    · rfl
    · rename_i hfail
      have hne : start ≠ m := fun he => hfail (he ▸ hm)
      exact ih _ (by omega) (by omega)

/-- Choose the first passing code. The bounded scan is tail recursive and
the outer `Nat.find` needs only logarithmically many prefix lengths. -/
def firstPassingCode (pass : ℕ → Bool) (h : ∃ m, pass m = true) : {m // pass m = true} := by
  let scan (b : ℕ) := scanPassingCodes pass (2^b) 0
  have hprefix : ∃ b, (scan b).isSome := by
    obtain ⟨m,hm⟩ := h
    exact ⟨m,scanPassingCodes_succeeds pass _ 0 m (Nat.zero_le _) (by simpa using Nat.lt_two_pow_self) hm⟩
  let b := Nat.find hprefix
  have hs : (scan b).isSome := Nat.find_spec hprefix
  let m := (scan b).get hs
  exact ⟨m,scanPassingCodes_sound pass (2^b) 0 m (Option.some_get hs).symm⟩

attribute [irreducible] firstPassingCode

end PeriodicAcoustic
