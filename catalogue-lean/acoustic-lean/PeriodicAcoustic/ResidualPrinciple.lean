import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! The Hilbert-space estimate used by the low-mode residual criterion (C576).
The application supplies a residual pairing for the candidate eigenvector and
a lower bound for the mass of its low modes. Taking norms allows either sign
in the residual identity. -/

namespace PeriodicAcoustic

variable {𝕜 H Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

/-- Testing the residual estimate at the observed part `P u` controls its norm. -/
theorem residual_observation_bound (P : H →L[𝕜] Y) (R : Y →L[𝕜] H) (u : H)
    (hpair : ∀ v, ‖inner 𝕜 v (P u)‖ ≤ ‖inner 𝕜 (R v) u‖) :
    ‖P u‖ ≤ ‖R‖ * ‖u‖ := by
  by_cases hz : P u = 0
  · simpa only [hz, norm_zero] using mul_nonneg (norm_nonneg R) (norm_nonneg u)
  have h : ‖P u‖ * ‖P u‖ ≤ ‖P u‖ * (‖R‖ * ‖u‖) := calc
    ‖P u‖ * ‖P u‖ = ‖inner 𝕜 (P u) (P u)‖ := by
      simp [inner_self_eq_norm_sq_to_K, pow_two]
    _ ≤ ‖inner 𝕜 (R (P u)) u‖ := hpair _
    _ ≤ ‖R (P u)‖ * ‖u‖ := norm_inner_le_norm _ _
    _ ≤ (‖R‖ * ‖P u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (R.le_opNorm _) (norm_nonneg _)
    _ = ‖P u‖ * (‖R‖ * ‖u‖) := by ac_rfl
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hz)

/-- A strict residual norm bound excludes every nonzero candidate satisfying
both the residual pairing and the lower bound on its observed norm. -/
theorem eq_zero_of_residual_lt_observation (P : H →L[𝕜] Y) (R : Y →L[𝕜] H) (u : H)
    {c : ℝ} (hpair : ∀ v, ‖inner 𝕜 v (P u)‖ ≤ ‖inner 𝕜 (R v) u‖)
    (hobs : c * ‖u‖ ≤ ‖P u‖) (hlt : ‖R‖ < c) : u = 0 := by
  by_contra hu
  exact (not_lt_of_ge (hobs.trans (residual_observation_bound P R u hpair)))
    (mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hu))

end PeriodicAcoustic
