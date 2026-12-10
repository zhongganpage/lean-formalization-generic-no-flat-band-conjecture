import PeriodicAcoustic.RationalComplexFourier

/-! A finite, exact test for weighted norms of Gaussian-rational matrices. -/

open Matrix
open scoped Matrix

namespace PeriodicAcoustic

/-- A norm bound with a rational congruence witness for the associated Gram matrix. -/
structure GaussianGramWitness (ι : Type*) where
  bound : ℚ
  factor : Inertia.RationalFactor (ι ⊕ ι)

namespace GaussianGramWitness

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Check an upper bound using only rational arithmetic. -/
def passesUpper (c : GaussianGramWitness J) (M : Matrix I J GaussianRat) (w : J → ℚ) (v : I → ℚ) : Bool :=
  decide (0 ≤ c.bound ∧ ∀ i, 0 ≤ c.factor.pivots i) &&
    c.factor.passes (Inertia.upperWeightedGram (M.map fun z => z.re) (M.map fun z => z.im) w v (c.bound^2))

/-- Check a lower bound using only rational arithmetic. -/
def passesLower (c : GaussianGramWitness J) (M : Matrix I J GaussianRat) (w : J → ℚ) (v : I → ℚ) : Bool :=
  decide (0 ≤ c.bound ∧ ∀ i, 0 ≤ c.factor.pivots i) &&
    c.factor.passes (Inertia.lowerWeightedGram (M.map fun z => z.re) (M.map fun z => z.im) w v (c.bound^2))

theorem bound_nonneg_of_passesUpper (c : GaussianGramWitness J) (M : Matrix I J GaussianRat)
    (w : J → ℚ) (v : I → ℚ) (h : c.passesUpper M w v = true) : 0 ≤ c.bound := by
  simp only [passesUpper, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem upper_sound (c : GaussianGramWitness J) (M : Matrix I J GaussianRat) (w : J → ℚ) (v : I → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (h : c.passesUpper M w v = true) (x : J → ℂ) :
    Inertia.complexWeightedNorm v (GaussianRat.complexMatrix M *ᵥ x) ≤
      (c.bound : ℝ) * Inertia.complexWeightedNorm w x := by
  simp only [passesUpper, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hp⟩, hgram⟩ := h
  rw [GaussianRat.complexMatrix_eq_parts]
  exact c.factor.upperWeightedNorm_sound _ _ w v c.bound hr hw hv hgram hp x

theorem lower_sound (c : GaussianGramWitness J) (M : Matrix I J GaussianRat) (w : J → ℚ) (v : I → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (h : c.passesLower M w v = true) (x : J → ℂ) :
    (c.bound : ℝ) * Inertia.complexWeightedNorm w x ≤
      Inertia.complexWeightedNorm v (GaussianRat.complexMatrix M *ᵥ x) := by
  simp only [passesLower, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hp⟩, hgram⟩ := h
  rw [GaussianRat.complexMatrix_eq_parts]
  exact c.factor.lowerWeightedNorm_sound _ _ w v c.bound hr hw hv hgram hp x

end GaussianGramWitness

end PeriodicAcoustic
