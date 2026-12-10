import PeriodicAcoustic.GaussianGramWitness
import PeriodicAcoustic.RationalGramExistence

/-! Every valid rational norm bound has a witness for the exact Gram check. -/

open Matrix PeriodicAcoustic.Inertia
open scoped Matrix

namespace PeriodicAcoustic.GaussianGramWitness

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A valid nonnegative rational upper bound always admits a passing witness. -/
theorem exists_passesUpper (M : Matrix I J GaussianRat) (w : J → ℚ) (v : I → ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (H : ∀ x, complexWeightedNorm v (GaussianRat.complexMatrix M *ᵥ x) ≤ (r : ℝ) * complexWeightedNorm w x) :
    ∃ c : GaussianGramWitness J, c.bound = r ∧ c.passesUpper M w v = true := by
  let Mr := M.map fun z => z.re
  let Mi := M.map fun z => z.im
  have hEnergy (x : J → ℂ) :
      complexWeightedEnergy v (rationalComplexMatrix Mr Mi *ᵥ x) ≤ ((r^2 : ℚ) : ℝ) * complexWeightedEnergy w x := by
    have h := H x
    rw [GaussianRat.complexMatrix_eq_parts] at h
    have hSq : complexWeightedNorm v (rationalComplexMatrix Mr Mi *ᵥ x)^2 ≤
        ((r : ℝ) * complexWeightedNorm w x)^2 := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (show (0 : ℝ) ≤ r by exact_mod_cast hr) (Real.sqrt_nonneg _))).mpr h
    rw [mul_pow,complexWeightedNorm_sq _ hv,complexWeightedNorm_sq _ hw,← Rat.cast_pow] at hSq
    exact hSq
  obtain ⟨c,hc,hp⟩ := exists_nonnegative_rationalFactor _ (upperWeightedGram_isSymm Mr Mi w v (r^2))
    (upperWeightedGram_nonnegative Mr Mi w v (r^2) hEnergy)
  refine ⟨⟨r,c⟩,rfl,?_⟩
  simp only [passesUpper,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hr,hp⟩,hc⟩

/-- A valid nonnegative rational lower bound always admits a passing witness. -/
theorem exists_passesLower (M : Matrix I J GaussianRat) (w : J → ℚ) (v : I → ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (H : ∀ x, (r : ℝ) * complexWeightedNorm w x ≤ complexWeightedNorm v (GaussianRat.complexMatrix M *ᵥ x)) :
    ∃ c : GaussianGramWitness J, c.bound = r ∧ c.passesLower M w v = true := by
  let Mr := M.map fun z => z.re
  let Mi := M.map fun z => z.im
  have hEnergy (x : J → ℂ) :
      ((r^2 : ℚ) : ℝ) * complexWeightedEnergy w x ≤ complexWeightedEnergy v (rationalComplexMatrix Mr Mi *ᵥ x) := by
    have h := H x
    rw [GaussianRat.complexMatrix_eq_parts] at h
    have hSq : ((r : ℝ) * complexWeightedNorm w x)^2 ≤
        complexWeightedNorm v (rationalComplexMatrix Mr Mi *ᵥ x)^2 :=
      (sq_le_sq₀ (mul_nonneg (show (0 : ℝ) ≤ r by exact_mod_cast hr) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).mpr h
    rw [mul_pow,complexWeightedNorm_sq _ hw,complexWeightedNorm_sq _ hv,← Rat.cast_pow] at hSq
    exact hSq
  obtain ⟨c,hc,hp⟩ := exists_nonnegative_rationalFactor _ (lowerWeightedGram_isSymm Mr Mi w v (r^2))
    (lowerWeightedGram_nonnegative Mr Mi w v (r^2) hEnergy)
  refine ⟨⟨r,c⟩,rfl,?_⟩
  simp only [passesLower,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hr,hp⟩,hc⟩

end PeriodicAcoustic.GaussianGramWitness
