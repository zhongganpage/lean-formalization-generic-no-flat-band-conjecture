import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic

/-! A retained finite product of shifted coefficients agrees exactly
with its global extension on rows where every sampled point stays
inside the preceding collar. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic.Class24

variable {I Γ E : Type*} [AddCommGroup E]

def shiftedWordPaths (shift : Γ → E) (z : E) : List (I × Γ) → List E
  | [] => [z]
  | (_,g)::rest => z::shiftedWordPaths shift (z-shift g) rest

def evalShiftedWord (shift : Γ → E) (A : I → E → Γ → ℂ) (z : E) : List (I × Γ) → ℂ
  | [] => 1
  | (i,g)::rest => A i z g*evalShiftedWord shift A (z-shift g) rest

theorem evalShiftedWord_eq_of_collar
    (shift : Γ → E) (A B : I → E → Γ → ℂ)
    (U : Set E) (hAgree : ∀ i z, z ∈ U → ∀ g, A i z g = B i z g)
    (word : List (I × Γ)) (z : E)
    (hPath : ∀ y ∈ shiftedWordPaths shift z word, y ∈ U) :
    evalShiftedWord shift A z word = evalShiftedWord shift B z word := by
  induction word generalizing z with
  | nil => rfl
  | cons step rest ih =>
    obtain ⟨i,g⟩ := step
    have hz : z ∈ U := hPath z (by simp only [shiftedWordPaths,List.mem_cons_self])
    have hRest (y : E) (hy : y ∈ shiftedWordPaths shift (z-shift g) rest) : y ∈ U :=
      hPath y (List.mem_cons_of_mem _ hy)
    simp only [evalShiftedWord,hAgree i z hz g,ih _ hRest]

theorem sum_retainedShiftedWords_eq_of_collar
    (shift : Γ → E) (A B : I → E → Γ → ℂ)
    (U : Set E) (hAgree : ∀ i z, z ∈ U → ∀ g, A i z g = B i z g)
    (W : Finset (List (I × Γ))) (c : List (I × Γ) → ℂ) (z : E)
    (hPath : ∀ word ∈ W, ∀ y ∈ shiftedWordPaths shift z word, y ∈ U) :
    ∑ word ∈ W, c word*evalShiftedWord shift A z word =
      ∑ word ∈ W, c word*evalShiftedWord shift B z word := by
  apply Finset.sum_congr rfl
  intro word hword
  rw [evalShiftedWord_eq_of_collar shift A B U hAgree word z (hPath word hword)]

end PeriodicAcoustic.Class24
