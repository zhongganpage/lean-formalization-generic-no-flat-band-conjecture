import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Pointwise classification of calibrated complex quadratic symbols in two dimensions. -/

noncomputable section

namespace PeriodicAcoustic.Remark068

def quadraticSymbol (A B D : ℂ) (x y : ℝ) : ℂ :=
  ((x^2+y^2 : ℝ) : ℂ)*A + ((x^2-y^2 : ℝ) : ℂ)*B + ((2*x*y : ℝ) : ℂ)*D

/-- In an orthonormal cotangent coframe, a nonzero complex quadratic with
constant normalized modulus is a scalar kinetic symbol or a chiral square. -/
theorem complex_quadratic_calibration_normal_form (A B D : ℂ) (R : ℝ) (hR : 0 < R)
    (h : ∀ x y : ℝ, ‖quadraticSymbol A B D x y‖^2 = R^2*(x^2+y^2)^2) :
    ∃ C : ℂ, ‖C‖ = R ∧
      ((∀ x y : ℝ, quadraticSymbol A B D x y = C * ((x^2+y^2 : ℝ) : ℂ)) ∨
      (∀ x y : ℝ, quadraticSymbol A B D x y = C * ((x : ℂ)+Complex.I*(y : ℂ))^2) ∨
      (∀ x y : ℝ, quadraticSymbol A B D x y = C * ((x : ℂ)-Complex.I*(y : ℂ))^2)) := by
  have norm_sq (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have hSample (x y : ℝ) :
      ((x^2+y^2)*A.re+(x^2-y^2)*B.re+(2*x*y)*D.re)^2 +
      ((x^2+y^2)*A.im+(x^2-y^2)*B.im+(2*x*y)*D.im)^2 = R^2*(x^2+y^2)^2 := by
    have hx := h x y
    rw [norm_sq] at hx
    simpa only [quadraticSymbol,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero] using hx
  have h₁ := hSample 1 0
  have h₂ := hSample 0 1
  have h₃ := hSample 1 1
  have h₄ := hSample 1 (-1)
  have h₅ := hSample 1 2
  norm_num at h₁ h₂ h₃ h₄ h₅
  have hAB : A.re*B.re+A.im*B.im = 0 := by nlinarith only [h₁,h₂]
  have hAD : A.re*D.re+A.im*D.im = 0 := by nlinarith only [h₃,h₄]
  have hABnorm : A.re^2+A.im^2+B.re^2+B.im^2 = R^2 := by nlinarith only [h₁,h₂]
  have hADnorm : A.re^2+A.im^2+D.re^2+D.im^2 = R^2 := by nlinarith only [h₃,h₄]
  have hBD : B.re*D.re+B.im*D.im = 0 := by nlinarith only [h₅,hAB,hAD,hABnorm,hADnorm]
  have hNormEq : ‖D‖ = ‖B‖ := by
    apply (sq_eq_sq₀ (norm_nonneg D) (norm_nonneg B)).mp
    rw [norm_sq,norm_sq]
    nlinarith only [hABnorm,hADnorm]
  by_cases hB : B = 0
  · have hD : D = 0 := norm_eq_zero.mp (by simpa [hB] using hNormEq)
    refine ⟨A,?_,Or.inl ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg A) hR.le).mp
      rw [norm_sq]
      simpa [hB] using hABnorm
    · intro x y
      simp [quadraticSymbol,hB,hD,mul_comm]
  let K := D/B
  have hKre : K.re = 0 := by
    change (D/B).re = 0
    rw [Complex.div_re]
    have hn : D.re*B.re+D.im*B.im = 0 := by linarith only [hBD]
    rw [← add_div,hn,zero_div]
  have hKn : ‖K‖ = 1 := by
    change ‖D/B‖ = 1
    rw [norm_div,hNormEq,div_self (norm_ne_zero_iff.mpr hB)]
  have hKim : K.im^2 = (1 : ℝ)^2 := by
    have h := congrArg (fun x : ℝ => x^2) hKn
    rw [norm_sq,hKre,zero_pow (by decide),zero_add] at h
    exact h
  have hK : K = Complex.I ∨ K = -Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hKim with hi | hi
    · exact Or.inl (Complex.ext (by simpa using hKre) (by simpa using hi))
    · exact Or.inr (Complex.ext (by simpa using hKre) (by simpa using hi))
  have hD : D = Complex.I*B ∨ D = -Complex.I*B := by
    rcases hK with hK | hK
    · exact Or.inl ((div_eq_iff hB).mp hK)
    · exact Or.inr ((div_eq_iff hB).mp hK)
  have hAD' : -(A.re*B.im)+A.im*B.re = 0 := by
    rcases hD with he | he <;>
      rw [he,Complex.mul_re,Complex.mul_im] at hAD <;>
      simp at hAD <;> linarith only [hAD]
  have hBsq : B.re^2+B.im^2 ≠ 0 := by
    rw [← norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hB)
  have hAr : A.re * (B.re^2+B.im^2) = 0 := by linear_combination B.re*hAB-B.im*hAD'
  have hAi : A.im * (B.re^2+B.im^2) = 0 := by linear_combination B.im*hAB+B.re*hAD'
  have hA : A = 0 := Complex.ext (by simpa using (mul_eq_zero.mp hAr).resolve_right hBsq)
    (by simpa using (mul_eq_zero.mp hAi).resolve_right hBsq)
  refine ⟨B,?_, Or.inr ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg B) hR.le).mp
    rw [norm_sq]
    simpa [hA] using hABnorm
  · rcases hD with he | he
    · refine Or.inl fun x y => ?_
      simp only [quadraticSymbol,hA,he,mul_zero,zero_add,Complex.ofReal_add,Complex.ofReal_sub,
        Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
      have hI := Complex.I_mul_I
      linear_combination -(B*(y : ℂ)^2)*hI
    · refine Or.inr fun x y => ?_
      simp only [quadraticSymbol,hA,he,mul_zero,zero_add,Complex.ofReal_add,Complex.ofReal_sub,
        Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
      have hI := Complex.I_mul_I
      linear_combination -(B*(y : ℂ)^2)*hI


end PeriodicAcoustic.Remark068
