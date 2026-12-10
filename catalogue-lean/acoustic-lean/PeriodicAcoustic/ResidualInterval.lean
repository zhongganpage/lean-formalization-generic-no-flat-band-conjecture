import PeriodicAcoustic.CoupledResidual
import Mathlib.Analysis.Convex.Segment

/-! A fixed trial matrix certifies an entire closed energy interval by two
strict endpoint checks. Each residual entry is affine in normalized energy
and the sum of its squared norms is convex. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic

theorem TrigTensor.residual_affine (A : TrigTensor) (q : Phase) (L H p t : ℝ)
    (hp : p + t = 1) (F : Finset Index) (U : Index → Index → ℂ) (m n : Index) :
    A.residual q (p * L + t * H) F U m n =
      (p : ℂ) * A.residual q L F U m n + (t : ℂ) * A.residual q H F U m n := by
  have hp' : p = 1 - t := by linarith
  subst p
  let C (s : ℝ) (j : Index) := (A.normalizedEntry q m j -
    (if m = j then (s : ℂ) else 0)) * U j n
  have hcol j : C ((1-t) * L + t * H) j =
      ((1-t : ℝ) : ℂ) * C L j + (t : ℂ) * C H j := by
    simp only [C]
    split_ifs <;> push_cast <;> ring
  change (∑ j ∈ F, C _ j) - _ = _ * ((∑ j ∈ F, C L j) - _) + _ * ((∑ j ∈ F, C H j) - _)
  simp_rw [hcol]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

private theorem norm_sq_mix (z w : ℂ) (p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hone : p + t = 1) :
    ‖(p : ℂ) * z + (t : ℂ) * w‖ ^ 2 ≤ p * ‖z‖ ^ 2 + t * ‖w‖ ^ 2 := by
  have h := norm_add_le ((p : ℂ) * z) ((t : ℂ) * w)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp, Real.norm_of_nonneg ht] at h
  apply ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h).trans
  apply sub_nonneg.mp
  have hdiff : p * ‖z‖ ^ 2 + t * ‖w‖ ^ 2 - (p * ‖z‖ + t * ‖w‖) ^ 2 =
      p * t * (‖z‖ - ‖w‖) ^ 2 := by
    have : p = 1 - t := by linarith
    rw [this]
    ring
  rw [hdiff]
  positivity

/-- Convexity holds for any finite target and row sets, before imposing the
row-coverage or coercivity assumptions needed for spectral applications. -/
theorem TrigTensor.residual_frobenius_convex (A : TrigTensor) (q : Phase)
    (F Y T : Finset Index) (U : Index → Index → ℂ) (L H p t : ℝ)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hone : p + t = 1) :
    (∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q (p * L + t * H) F U m n‖ ^ 2) ≤
      p * (∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q L F U m n‖ ^ 2) +
      t * (∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q H F U m n‖ ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  apply Finset.sum_le_sum
  intro m _
  rw [A.residual_affine q L H p t hone]
  exact norm_sq_mix _ _ p t hp ht hone

/-- With the same phase, trial matrix and row coverage, two strict tests
exclude every energy in the closed interval between their endpoints. -/
theorem TrigTensor.omitted_of_residual_endpoints (A : TrigTensor) (q : Phase) (a : ℝ)
    (K : ℕ) (F T : Finset Index) (U : Index → Index → ℂ)
    {L H s : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ j, |q j| ≤ 1/2)
    (hT : A.residualRows (modeCube K) F ⊆ T)
    (hL : L < a * ((K : ℝ) + 1/2)^2 *
      (1 - ∑ n ∈ modeCube K, ∑ m ∈ T, ‖A.residual q L F U m n‖ ^ 2))
    (hH : H < a * ((K : ℝ) + 1/2)^2 *
      (1 - ∑ n ∈ modeCube K, ∑ m ∈ T, ‖A.residual q H F U m n‖ ^ 2))
    (hsL : L ≤ s) (hsH : s ≤ H) :
    ¬ Present A.field (physicalPhase q) (4 * Real.pi^2 * s) := by
  apply A.omitted_of_residual q s a K F T U ha hell hq hT
  let r (x : ℝ) := ∑ n ∈ modeCube K, ∑ m ∈ T, ‖A.residual q x F U m n‖ ^ 2
  let W := a * ((K : ℝ) + 1/2)^2
  change L < W * (1 - r L) at hL
  change H < W * (1 - r H) at hH
  change s < W * (1 - r s)
  have hs : s ∈ segment ℝ L H := by
    rw [segment_eq_Icc (hsL.trans hsH)]
    exact ⟨hsL, hsH⟩
  obtain ⟨p, t, hp, ht, hone, hmix⟩ := hs
  change p * L + t * H = s at hmix
  by_cases hp0 : p = 0
  · have ht1 : t = 1 := by linarith
    simpa [← hmix, hp0, ht1] using hH
  have hcomb := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hL (lt_of_le_of_ne hp (Ne.symm hp0)))
    (mul_le_mul_of_nonneg_left hH.le ht)
  have heq : p * (W * (1 - r L)) + t * (W * (1 - r H)) =
      W * (1 - (p * r L + t * r H)) := by
    linear_combination W * hone
  rw [hmix, heq] at hcomb
  have hconv : r s ≤ p * r L + t * r H := by
    rw [← hmix]
    exact A.residual_frobenius_convex q F (modeCube K) T U L H p t hp ht hone
  exact hcomb.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hconv 1) (by dsimp [W]; positivity))

end PeriodicAcoustic
