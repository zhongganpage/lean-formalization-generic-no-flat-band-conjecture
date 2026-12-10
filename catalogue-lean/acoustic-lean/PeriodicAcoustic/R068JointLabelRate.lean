import PeriodicAcoustic.R068JointSpectralLabel
import Mathlib.Analysis.Real.Sqrt

/-! Uniform simultaneous spectral localization at the fourth-root scale. -/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic.Remark068

def fourthRootScale (N : ℝ) : ℝ := (Real.sqrt (Real.sqrt N))⁻¹

theorem fourthRootScale_sq (N : ℝ) :
    fourthRootScale N ^ 2 = (Real.sqrt N)⁻¹ := by
  rw [fourthRootScale,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg N)]

theorem tendsto_fourthRootScale_nat :
    Tendsto (fun n : ℕ => fourthRootScale n) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

/-- The squared residual bound C/N for a normalized common packet gives
one joint label within N⁻¹/⁴ of all the scaled symbols at once. -/
theorem exists_joint_label_of_fourth_root_residual {ι J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis ι ℂ H) (u : H) (hu : ‖u‖ = 1)
    (residual : J → H) (eigenvalue : J → ι → ℝ) (target : J → ℝ)
    (hCoeff : ∀ j i, B.repr (residual j) i =
      ((eigenvalue j i - target j : ℝ) : ℂ) * B.repr u i)
    {C N : ℝ} (hC : 0 ≤ C) (hCN : C^2 < N)
    (hSmall : (∑ j, ‖residual j‖^2) ≤ C/N) :
    ∃ i, ∀ j, |eigenvalue j i - target j| ≤ fourthRootScale N := by
  have hN : 0 < N := (sq_nonneg C).trans_lt hCN
  have hC' : C < Real.sqrt N := (Real.lt_sqrt hC).mpr hCN
  have hS : (Real.sqrt N)⁻¹ * N = Real.sqrt N := by
    conv_lhs => arg 2; rw [← Real.sq_sqrt hN.le]
    rw [pow_two, inv_mul_cancel_left₀ (Real.sqrt_pos.2 hN).ne']
  apply exists_joint_label_of_residuals B u hu residual eigenvalue target hCoeff
    (fourthRootScale N) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply hSmall.trans_lt
  rw [fourthRootScale_sq N,div_lt_iff₀ hN,hS]
  exact hC'

/-- On a family of common packets, a bounded C/N residual estimate at
each shell point delivers joint labels at the same vanishing scale. -/
theorem eventual_joint_labels_of_packet_estimates {X ι J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis ι ℂ H) (u : X → ℕ → H) (hU : ∀ x n, ‖u x n‖ = 1)
    (residual : X → ℕ → J → H) (eigenvalue : ℕ → ι → J → ℝ) (target : X → J → ℝ)
    (hCoeff : ∀ x n j i, B.repr (residual x n j) i =
      ((eigenvalue n i j - target x j : ℝ) : ℂ) * B.repr (u x n) i)
    (hPacket : ∀ x, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, (∑ j, ‖residual x n j‖^2) ≤ C/(n:ℝ)) :
    ∀ x, ∀ᶠ n : ℕ in atTop, ∃ i, ∀ j, |eigenvalue n i j-target x j| ≤ fourthRootScale n := by
  intro x
  obtain ⟨C,hC,hSmall⟩ := hPacket x
  have hLarge : ∀ᶠ n : ℕ in atTop, C^2 < (n:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (C^2))
  filter_upwards [hSmall,hLarge] with n hn hn'
  exact exists_joint_label_of_fourth_root_residual B (u x n) (hU x n)
    (residual x n) (fun j i => eigenvalue n i j) (target x) (hCoeff x n) hC hn' hn

end PeriodicAcoustic.Remark068
