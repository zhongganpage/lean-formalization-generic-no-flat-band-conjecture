import PeriodicAcoustic.Class63LiftReplaySoundness

/-! A truncation of the exterior cannot increase the full boundary
Gram term in the source lower comparison matrix. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y W : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem liftSchur_lower_with_full_boundaryGram
    (Z Z₀ : X →L[ℂ] X) (C : Y →L[ℂ] X) (Dinv : Y →L[ℂ] Y)
    (F : X →L[ℂ] W) (P : W →L[ℂ] Y) (hP : ‖P‖ ≤ 1) (hC : C.adjoint = P.comp F)
    {r δ : ℝ} (hZ : ‖Z-Z₀‖ ≤ r) (hD : ‖Dinv‖ ≤ δ) (u : X) :
    (inner ℂ u ((Z₀-r • (1 : X →L[ℂ] X)-δ • (F.adjoint.comp F)) u)).re ≤
      (inner ℂ u (Z u-C (Dinv (C.adjoint u)))).re := by
  have hCF : ‖C.adjoint u‖ ≤ ‖F u‖ := by
    rw [hC,ContinuousLinearMap.comp_apply]
    exact (P.le_opNorm (F u)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg (F u)))
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hCF 2)
    ((norm_nonneg Dinv).trans hD)
  have h1 : (inner ℂ u u).re = ‖u‖^2 := by exact (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  have h2 : (inner ℂ u (F.adjoint (F u))).re = ‖F u‖^2 := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (F u)).symm
  have h := (liftSchur_quadratic_bracket Z Z₀ C Dinv hZ hD u).1
  simp only [sub_apply,smul_apply,
    ContinuousLinearMap.comp_apply,one_apply_eq_self,inner_sub_right,
    inner_smul_right_eq_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,h1,h2]
  simp only [inner_sub_right,Complex.sub_re] at h
  linarith only [h,hSq]

end PeriodicAcoustic.Class63
