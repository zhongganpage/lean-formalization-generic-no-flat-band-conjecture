import PeriodicAcoustic.Class40RationalCover
import Mathlib.NumberTheory.Real.Irrational

/-! Every residual period vector fits either the marked rational chart
or the irrational shell-separation case. -/

noncomputable section

open Set UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.Class40

open Class37 Class43

/-- A pair of rational coordinates has one positive integer denominator. -/
theorem exists_rationalSlope_of_coordinatewise_rational
    (c : TransversePhase) (hc : ∀ i : Fin 2, ∃ r : ℚ, (r : ℝ) = c i) :
    ∃ q : ℕ, 0 < q ∧ ∃ b : Fin 2 → ℤ, c = rationalSlope q b := by
  obtain ⟨r,hr⟩ := hc 0
  obtain ⟨s,hs⟩ := hc 1
  let q := r.den*s.den
  let b : Fin 2 → ℤ := ![r.num*(s.den : ℤ),s.num*(r.den : ℤ)]
  have hr₀ : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hs₀ : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_nz
  refine ⟨q,Nat.mul_pos (Nat.pos_of_ne_zero r.den_nz) (Nat.pos_of_ne_zero s.den_nz),b,?_⟩
  funext i
  fin_cases i
  · change c 0 = ((r.num*(s.den : ℤ) : ℤ) : ℝ)/(q : ℝ)
    rw [← hr,Rat.cast_def]
    simp only [q,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    field_simp [hr₀,hs₀]
  · change c 1 = ((s.num*(r.den : ℤ) : ℤ) : ℝ)/(q : ℝ)
    rw [← hs,Rat.cast_def]
    simp only [q,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    field_simp [hr₀,hs₀]

/-- Classical dichotomy for the two fixed periods of a closed slope. -/
theorem rationalSlope_or_exists_irrational (c : TransversePhase) :
    (∃ q : ℕ, 0 < q ∧ ∃ b : Fin 2 → ℤ, c = rationalSlope q b) ∨
      ∃ i : Fin 2, Irrational (c i) := by
  classical
  by_cases h : ∃ i : Fin 2, Irrational (c i)
  · exact Or.inr h
  · apply Or.inl
    apply exists_rationalSlope_of_coordinatewise_rational
    intro i
    have hi : ¬ Irrational (c i) := fun hi => h ⟨i,hi⟩
    simpa only [Irrational,Set.mem_range,not_not] using hi

end PeriodicAcoustic.Class40

