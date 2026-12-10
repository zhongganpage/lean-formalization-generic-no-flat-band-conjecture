import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exact transfer of a relative residual through an invertible
similarity and a small right factor. The new error is added after
the current stage amplification. -/

noncomputable section

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem reciprocal_one_sub_le_exp_two_mul {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1/2) :
    (1-t)⁻¹ ≤ Real.exp (2*t) := by
  have hp : 0 < 1-t := by linarith only [h₁]
  calc
    _ = 1/(1-t) := by rw [one_div]
    _ ≤ 1+2*t := by
      apply (div_le_iff₀ hp).mpr
      nlinarith only [mul_nonneg h₀ (show 0 ≤ 1-2*t by linarith only [h₁])]
    _ ≤ _ := Real.add_one_le_exp _ |>.trans' (by rw [add_comm])

theorem relativeResidual_le_of_similarity_rightFactor
    (A A' E F T R : H →L[ℂ] H) (s ε : ℝ)
    (hE : ‖E‖ ≤ Real.exp s) (hF : ‖F‖ ≤ Real.exp s)
    (hInv : F.comp E = ContinuousLinearMap.id ℂ H)
    (hT : ‖T‖ ≤ 1/2) (hR : ‖R‖ ≤ ε)
    (v : H) (hv : v ≠ 0)
    (hTransfer : A' ((1+T) (E v)) = E (A v)+R ((1+T) (E v))) :
    let v' := (1+T) (E v)
    v' ≠ 0 ∧ ‖A' v'‖/‖v'‖ ≤ Real.exp (2*(s+‖T‖))*(‖A v‖/‖v‖)+ε := by
  intro v'
  have hT₀ : 0 ≤ ‖T‖ := norm_nonneg _
  have hT₁ : 0 < 1-‖T‖ := by linarith only [hT]
  have hIdent : F (E v) = v := by
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hInv v
  have hvE : ‖v‖ ≤ Real.exp s*‖E v‖ := by
    calc
      ‖v‖ = ‖F (E v)‖ := congrArg norm hIdent.symm
      _ ≤ _ := (F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  have hRight : (1-‖T‖)*‖E v‖ ≤ ‖v'‖ := by
    have he : E v = v'-T (E v) := by simp only [v',add_apply,one_apply_eq_self,add_sub_cancel_right]
    have h := norm_sub_le v' (T (E v))
    have hOp := T.le_opNorm (E v)
    rw [← he] at h
    simp only [sub_mul,one_mul]
    linarith only [h,hOp]
  have hv' : v' ≠ 0 := by
    intro h0
    have hvE₀ : 0 < ‖E v‖ := by
      by_contra! he
      have h : Real.exp s*‖E v‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) he
      exact (norm_pos_iff.mpr hv).not_ge (hvE.trans h)
    rw [h0,norm_zero] at hRight
    exact (mul_pos hT₁ hvE₀).not_ge hRight
  have hRatio : ‖v‖ ≤ ((Real.exp s)*((1-‖T‖)⁻¹))*‖v'‖ := by
    have h : ‖E v‖ ≤ ‖v'‖/(1-‖T‖) := by
      apply (le_div_iff₀ hT₁).mpr
      exact (mul_comm ‖E v‖ (1-‖T‖)).le.trans hRight
    refine hvE.trans ((mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_)
    ring
  have hρ : 0 ≤ ‖A v‖/‖v‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hEq : (‖A v‖/‖v‖)*‖v‖ = ‖A v‖ := div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne'
  have hAmplification : (Real.exp s)^2*((1-‖T‖)⁻¹) ≤ Real.exp (2*(s+‖T‖)) := by
    calc
      _ ≤ (Real.exp s)^2*Real.exp (2*‖T‖) :=
        mul_le_mul_of_nonneg_left (reciprocal_one_sub_le_exp_two_mul hT₀ hT) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; push_cast; ring
  refine ⟨hv', (div_le_iff₀ (norm_pos_iff.mpr hv')).mpr ?_⟩
  have hTransfer' : A' v' = E (A v)+R v' := hTransfer
  rw [hTransfer']
  calc
    _ ≤ ‖E (A v)‖+‖R v'‖ := norm_add_le _ _
    _ ≤ Real.exp s*‖A v‖+ε*‖v'‖ :=
      add_le_add ((E.le_opNorm _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _)))
        ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
    _ = Real.exp s*((‖A v‖/‖v‖)*‖v‖)+ε*‖v'‖ := by rw [hEq]
    _ ≤ Real.exp s*((‖A v‖/‖v‖)*(((Real.exp s)*((1-‖T‖)⁻¹))*‖v'‖))+ε*‖v'‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRatio hρ) (Real.exp_nonneg _)) le_rfl
    _ = ((Real.exp s)^2*((1-‖T‖)⁻¹))*(‖A v‖/‖v‖)*‖v'‖+ε*‖v'‖ := by ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAmplification hρ)
        (norm_nonneg _)) le_rfl

end PeriodicAcoustic.Class20
