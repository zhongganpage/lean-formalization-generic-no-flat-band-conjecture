import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Strictness of a limiting return gain follows from a lower bound on
its normal defect. This criterion only uses the bounded return operator. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem normalDefect_norm_sq_le (G : H →L[ℂ] H) (hG : ‖G‖ ≤ (2:ℝ)) (v : H) :
    ‖v-(1/4:ℂ) • G.adjoint (G v)‖^2 ≤ ‖v‖^2-(1/4:ℝ)*‖G v‖^2 := by
  have hAdj : ‖G.adjoint (G v)‖ ≤ 2*‖G v‖ := by
    apply (G.adjoint.le_opNorm (G v)).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hG (norm_nonneg _)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hAdj 2
  have hScale : (1/4:ℂ) = ((1/4:ℝ):ℂ) := by norm_num
  have hSize : ‖(1/4:ℂ) • G.adjoint (G v)‖^2 ≤ (1/4:ℝ)*‖G v‖^2 := by
    rw [hScale,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ))]
    nlinarith only [hSq]
  have hPair : (inner ℂ v ((1/4:ℂ) • G.adjoint (G v))).re = (1/4:ℝ)*‖G v‖^2 := by
    rw [inner_smul_right,ContinuousLinearMap.adjoint_inner_right,hScale,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg ((1/4:ℝ)*·) (norm_sq_eq_re_inner (𝕜 := ℂ) (G v)).symm
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,hPair]
  linarith only [hSize]

/-- A uniform defect bound at the critical scale forces the strict
small-gain inequality, without a boundedness assumption on the full lift. -/
theorem opNorm_lt_two_of_normalDefect_lower (G : H →L[ℂ] H) (hG : ‖G‖ ≤ (2:ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hDefect : ∀ v, δ*‖G v‖ ≤ ‖v-(1/4:ℂ) • G.adjoint (G v)‖) :
    ‖G‖ < (2:ℝ) := by
  let b := δ^2+(1/4:ℝ)
  have hb : 0 < b := by positivity
  let c := Real.sqrt (1/b)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcSq : c^2 = 1/b := Real.sq_sqrt (by positivity)
  have hcLt : c < 2 := by
    apply (sq_lt_sq₀ hc (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [hcSq]
    apply (div_lt_iff₀ hb).mpr
    dsimp [b]
    nlinarith only [sq_pos_of_pos hδ]
  refine (G.opNorm_le_bound hc ?_).trans_lt hcLt
  intro v
  have h := pow_le_pow_left₀ (mul_nonneg hδ.le (norm_nonneg _)) (hDefect v) 2
  rw [mul_pow] at h
  have hv : b*‖G v‖^2 ≤ ‖v‖^2 := by
    dsimp [b]
    nlinarith only [h,normalDefect_norm_sq_le G hG v]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow,hcSq,div_mul_eq_mul_div,one_mul]
  exact (le_div_iff₀ hb).mpr (by rwa [mul_comm (‖G v‖^2) b])

end PeriodicAcoustic.Class63
