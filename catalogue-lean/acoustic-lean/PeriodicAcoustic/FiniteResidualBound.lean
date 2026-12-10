import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators

/-! Finite Fourier residual matrices give a bound for the observed coefficient
mass using the sum of squared entries of the residual matrix. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

/-- If the tested coefficients equal the negative adjoint residual applied
to a vector of mass at most M, their mass is at most M times the squared
Frobenius norm of the rectangular residual matrix. -/
theorem finite_residual_mass_bound {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℂ) (v : κ → ℂ) (R : κ → ι → ℂ) {M : ℝ}
    (hM : (∑ m ∈ T, ‖v m‖ ^ 2) ≤ M)
    (hres : ∀ n ∈ S, u n = -(∑ m ∈ T, conj (R m n) * v m)) :
    (∑ n ∈ S, ‖u n‖ ^ 2) ≤ (∑ n ∈ S, ∑ m ∈ T, ‖R m n‖ ^ 2) * M := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  have hnorm : ‖u n‖ ≤ ∑ m ∈ T, ‖R m n‖ * ‖v m‖ := by
    rw [hres n hn, norm_neg]
    simpa only [Complex.norm_mul, Complex.norm_conj] using
      norm_sum_le T (fun m => conj (R m n) * v m)
  calc
    ‖u n‖ ^ 2 ≤ (∑ m ∈ T, ‖R m n‖ * ‖v m‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnorm)).mpr hnorm
    _ ≤ (∑ m ∈ T, ‖R m n‖ ^ 2) * ∑ m ∈ T, ‖v m‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq T (fun m => ‖R m n‖) (fun m => ‖v m‖)
    _ ≤ (∑ m ∈ T, ‖R m n‖ ^ 2) * M :=
      mul_le_mul_of_nonneg_left hM (Finset.sum_nonneg fun m _ => sq_nonneg _)

/-- For Gaussian-rational entries, the squared Frobenius norm is the cast
of a finite sum computed entirely over the rationals. -/
theorem gaussian_frobenius_sq {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (re im : κ → ι → ℚ) :
    (∑ n ∈ S, ∑ m ∈ T, ‖Complex.mk (re m n : ℝ) (im m n : ℝ)‖ ^ 2) =
      ((∑ n ∈ S, ∑ m ∈ T, ((re m n) ^ 2 + (im m n) ^ 2) : ℚ) : ℝ) := by
  simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]

end PeriodicAcoustic
