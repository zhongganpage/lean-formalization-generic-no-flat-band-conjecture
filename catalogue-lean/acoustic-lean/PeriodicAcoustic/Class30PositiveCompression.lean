import PeriodicAcoustic.Class30SignedMargin
import Mathlib.Analysis.Complex.Basic

/-! The exact first-harmonic same-sign reserve on finite axial sequences. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class30

def positiveAxialMomentum (n : ℕ) : ℝ := (2*(n : ℝ)+1)*Real.pi

theorem positiveAxialMomentum_pos (n : ℕ) : 0 < positiveAxialMomentum n := by
  unfold positiveAxialMomentum
  positivity

private theorem positiveAxialMomentum_step (n : ℕ) :
    (positiveAxialMomentum n+positiveAxialMomentum (n+1))+
      (positiveAxialMomentum (n+1)+positiveAxialMomentum (n+1+1)) =
        4*positiveAxialMomentum (n+1) := by
  simp only [positiveAxialMomentum,Nat.cast_add,Nat.cast_one]
  ring

theorem firstHarmonic_paired_mass_eq (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      (positiveAxialMomentum n+positiveAxialMomentum (n+1))*(a n+a (n+1)))+
        (positiveAxialMomentum N+positiveAxialMomentum (N+1))*a N =
      4*(∑ n ∈ Finset.range (N+1), positiveAxialMomentum n*a n) := by
  induction N with
  | zero =>
      norm_num [positiveAxialMomentum]
      ring
  | succ N ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have hStep := positiveAxialMomentum_step N
      linear_combination ih+a (N+1)*hStep

theorem firstHarmonic_paired_mass_le (a : ℕ → ℝ) (h : ∀ i, 0 ≤ a i) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      (positiveAxialMomentum n+positiveAxialMomentum (n+1))*(a n+a (n+1))) ≤
      4*(∑ n ∈ Finset.range (N+1), positiveAxialMomentum n*a n) := by
  rw [← firstHarmonic_paired_mass_eq a N]
  exact le_add_of_nonneg_right (mul_nonneg
    (add_nonneg (positiveAxialMomentum_pos N).le (positiveAxialMomentum_pos (N+1)).le) (h N))

def firstHarmonicPositiveCompression (a₀ : ℝ) (c : ℂ) (u : ℕ → ℂ) (N : ℕ) : ℝ :=
  2*a₀*(∑ n ∈ Finset.range (N+1),positiveAxialMomentum n*‖u n‖^2) +
    2*(∑ n ∈ Finset.range N,
      (positiveAxialMomentum n+positiveAxialMomentum (n+1))*(conj (u n)*c*u (n+1)).re)

/-- The same-sign anticommutator controls the axial weighted mass by
the exact positive contrast reserve (2(a₀-2‖c‖)). -/
theorem firstHarmonicPositiveCompression_leading_gap
    (a₀ : ℝ) (c : ℂ) (u : ℕ → ℂ) (N : ℕ) :
    2*(a₀-2*‖c‖)*(∑ n ∈ Finset.range (N+1),positiveAxialMomentum n*‖u n‖^2) ≤
      firstHarmonicPositiveCompression a₀ c u N := by
  have hEdge (n : ℕ) :
      -‖c‖*((positiveAxialMomentum n+positiveAxialMomentum (n+1))*
        (‖u n‖^2+‖u (n+1)‖^2)) ≤
        2*((positiveAxialMomentum n+positiveAxialMomentum (n+1))*(conj (u n)*c*u (n+1)).re) := by
    have hRe : -(‖u n‖*‖c‖*‖u (n+1)‖) ≤ (conj (u n)*c*u (n+1)).re := by
      simpa only [norm_mul,Complex.norm_conj] using
        (abs_le.mp (Complex.abs_re_le_norm (conj (u n)*c*u (n+1)))).1
    have hYoung : 2*‖u n‖*‖u (n+1)‖ ≤ ‖u n‖^2+‖u (n+1)‖^2 := by
      nlinarith only [sq_nonneg (‖u n‖-‖u (n+1)‖)]
    have hScaled := mul_le_mul_of_nonneg_left hYoung (norm_nonneg c)
    have hReal : -‖c‖*(‖u n‖^2+‖u (n+1)‖^2) ≤ 2*(conj (u n)*c*u (n+1)).re := by
      nlinarith only [hRe,hScaled]
    have hWeight := add_nonneg (positiveAxialMomentum_pos n).le (positiveAxialMomentum_pos (n+1)).le
    have h := mul_le_mul_of_nonneg_left hReal hWeight
    nlinarith only [h]
  have hSum := Finset.sum_le_sum (s := Finset.range N) (fun n _ => hEdge n)
  simp only [← Finset.mul_sum] at hSum
  have hMass := firstHarmonic_paired_mass_le (fun n => ‖u n‖^2) (fun _ => sq_nonneg _) N
  have hScaled := mul_le_mul_of_nonpos_left hMass (neg_nonpos.mpr (norm_nonneg c))
  unfold firstHarmonicPositiveCompression
  nlinarith only [hSum,hScaled]

end PeriodicAcoustic.Class30
