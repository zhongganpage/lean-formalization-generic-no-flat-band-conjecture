import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-! The finite projective-direction test for homogeneous crossing coefficients. -/

noncomputable section

namespace PeriodicAcoustic.Remark154

open Polynomial

/-- The projective top coefficient is the probe at infinity. The other directions correspond
to distinct finite slopes. Degree plus one projective zeros force the whole coefficient to vanish. -/
theorem polynomial_zero_of_projective_probes {n : ℕ} (p : ℝ[X]) (hn : p.natDegree ≤ n)
    (S : Finset ℝ) (hinfinity : Bool) (hc : n < S.card + if hinfinity then 1 else 0)
    (hzero : ∀ s ∈ S, p.eval s = 0) (htop : hinfinity = true → p.coeff n = 0) : p = 0 := by
  classical
  by_contra hp
  have hsub : S ⊆ p.roots.toFinset := by
    intro s hs
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact hzero s hs
  have hcard : S.card ≤ p.natDegree := (Finset.card_le_card hsub).trans
    (p.roots.toFinset_card_le.trans (Polynomial.card_roots' p))
  cases hinfinity
  · simp only [Bool.false_eq_true, ite_false, add_zero] at hc
    exact (not_lt_of_ge (hcard.trans hn)) hc
  · have hn' : p.natDegree < n := by
      apply lt_of_le_of_ne hn
      intro hnEq
      apply Polynomial.leadingCoeff_ne_zero.mpr hp
      rw [Polynomial.leadingCoeff, hnEq]
      exact htop rfl
    simp only [ite_true] at hc
    omega


end PeriodicAcoustic.Remark154
