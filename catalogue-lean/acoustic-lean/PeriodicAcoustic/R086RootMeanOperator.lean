import PeriodicAcoustic.Class20RightNeumannTail
import PeriodicAcoustic.R082FastCharacter

/-! A bounded right normalization with a retained ordinary root trace. -/

noncomputable section

open scoped NNReal

namespace PeriodicAcoustic.R086

theorem sampledDiagonal_error_le {E : Type*} [NormedAddCommGroup E]
    (f T M Me : E → ℂ) (x shift : E) {h d N L : ℝ} (hN : 0 < N)
    {K : ℝ≥0} {U : Set E} (hLip : LipschitzOnWith K f U)
    (hx : x ∈ U) (hs : x+shift ∈ U) (hshift : ‖shift‖ ≤ h*d*L)
    (hdivision : f x*T x = M x-Me x) :
    ‖(f (x+shift)*T x-(M x-Me x))/(N : ℂ)‖ ≤ (K : ℝ)*L*‖T x‖*(h*d/N) := by
  have hdifference := hLip.norm_sub_le hs hx
  rw [add_sub_cancel_left] at hdifference
  rw [← hdivision,← sub_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hN.le]
  apply (div_le_iff₀ hN).mpr
  have h := mul_le_mul_of_nonneg_right
    (hdifference.trans (mul_le_mul_of_nonneg_left hshift (NNReal.coe_nonneg K))) (norm_nonneg (T x))
  convert h using 1
  field_simp [hN.ne']

theorem rightNormalization_expansion {A : Type*} [Ring A] [Algebra ℝ A]
    (F M Me W T defect : A) (n d : ℝ)
    (hdivision : F*T = M-Me+defect) :
    (F+n • M+d • W)*(1-n • T) =
      F+n • Me+d • W-(n • defect+(n*n) • (M*T)+(d*n) • (W*T)) := by
  rw [mul_sub,mul_one,add_mul,add_mul,mul_smul_comm,hdivision]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,smul_sub]
  rw [mul_comm n d]
  abel

theorem rightNormalization_remainder_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (F M Me W T defect : A) {N d h L : ℝ} (hN : 0 < N) (hd : 0 ≤ d)
    (hdivision : F*T = M-Me+defect) (hdefect : ‖defect‖ ≤ L*h*d) :
    ‖(F+N⁻¹ • M+d • W)*(1-N⁻¹ • T)-(F+N⁻¹ • Me+d • W)‖ ≤
      L*h*d/N+‖M‖*‖T‖/N^2+d*‖W‖*‖T‖/N := by
  rw [rightNormalization_expansion F M Me W T defect N⁻¹ d hdivision]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  have hn : 0 ≤ N⁻¹ := inv_nonneg.mpr hN.le
  calc
    _ ≤ ‖N⁻¹ • defect‖+‖(N⁻¹*N⁻¹) • (M*T)‖+‖(d*N⁻¹) • (W*T)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ N⁻¹*(L*h*d)+(N⁻¹*N⁻¹)*(‖M‖*‖T‖)+(d*N⁻¹)*(‖W‖*‖T‖) := by
      simp only [norm_smul,Real.norm_of_nonneg hn,Real.norm_of_nonneg (mul_nonneg hn hn),
        Real.norm_of_nonneg (mul_nonneg hd hn)]
      gcongr
      · exact norm_mul_le _ _
      · exact norm_mul_le _ _
    _ = _ := by simp only [div_eq_mul_inv,pow_two,mul_inv]; ring

theorem rightNormalization_boundedInverse {A : Type*}
    [NormedRing A] [NormOneClass A] [CompleteSpace A] [NormedAlgebra ℝ A]
    (T : A) {N : ℝ} (hN : 0 < N) (hsmall : ‖T‖ < N) :
    ∃ J : A, (1-N⁻¹ • T)*J = 1 ∧ J*(1-N⁻¹ • T) = 1 ∧
      ‖(1-N⁻¹ • T)-1‖ = ‖T‖/N ∧ ‖J‖ ≤ 1/(1-‖T‖/N) := by
  let r := -(N⁻¹ • T)
  have hr : ‖r‖ = ‖T‖/N := by
    simp only [r,norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
    ring
  have hrSmall : ‖r‖ < 1 := by rw [hr,div_lt_iff₀ hN,one_mul]; exact hsmall
  refine ⟨Class20.stageRightInverse r,?_,?_,?_,?_⟩
  · simpa only [r,sub_eq_add_neg] using Class20.one_add_mul_stageRightInverse r hrSmall
  · simpa only [r,sub_eq_add_neg] using Class20.stageRightInverse_mul_one_add r hrSmall
  · rw [sub_right_comm,sub_self,zero_sub]
    exact hr
  · rw [← hr]
    exact Class20.norm_stageRightInverse_le r hrSmall

end PeriodicAcoustic.R086
