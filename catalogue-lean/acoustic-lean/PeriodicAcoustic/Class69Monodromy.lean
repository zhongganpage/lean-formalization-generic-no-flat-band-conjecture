import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! A common non-real Bloch multiplier excludes every real scalar
determinant-one monodromy, independently of the channel potential. -/

open Matrix Complex
open scoped Matrix

namespace PeriodicAcoustic.Class69

theorem complexifiedMonodromy_det_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (M.map Complex.ofReal-μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      μ^2 - ((M 0 0+M 1 1 : ℝ) : ℂ)*μ + (M.det : ℂ) := by
  simp [Matrix.det_fin_two,Matrix.sub_apply,Matrix.smul_apply]
  ring

/-- Nonreal roots of the characteristic polynomial of a real
determinant-one two-by-two matrix lie on the complex unit circle. -/
theorem normSq_eq_one_of_nonreal_monodromy_root
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hDet : M.det = 1) (μ : ℂ) (hIm : μ.im ≠ 0)
    (hRoot : (M.map Complex.ofReal-μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    Complex.normSq μ = 1 := by
  rw [complexifiedMonodromy_det_sub,hDet,Complex.ofReal_one] at hRoot
  have hI := congrArg Complex.im hRoot
  have hR := congrArg Complex.re hRoot
  simp only [pow_two,Complex.sub_im,Complex.add_im,Complex.one_im,Complex.zero_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at hI
  simp only [pow_two,Complex.sub_re,Complex.add_re,Complex.one_re,Complex.zero_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hR
  have hProd : μ.im*(2*μ.re-(M 0 0+M 1 1)) = 0 := by linarith only [hI]
  have hTrace : 2*μ.re = M 0 0+M 1 1 := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hIm)
  rw [← hTrace] at hR
  rw [Complex.normSq_apply]
  nlinarith only [hR]

/-- The scalar monodromy omits the source Bloch multiplier
(i e^{-1}), even when the positive channel profiles have large contrast. -/
theorem monodromy_det_sub_i_exp_neg_one_ne_zero
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hDet : M.det = 1) :
    (M.map Complex.ofReal-(Complex.I * (Real.exp (-1) : ℂ)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
  let μ := Complex.I * (Real.exp (-1) : ℂ)
  have hIm : μ.im ≠ 0 := by
    change (Complex.I * (Real.exp (-1) : ℂ)).im ≠ 0
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,one_mul,zero_add]
    exact (Real.exp_pos (-1)).ne'
  have hN : Complex.normSq μ < 1 := by
    rw [show μ = _ from rfl,Complex.normSq_mul,Complex.normSq_I,one_mul,Complex.normSq_ofReal]
    have hExp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith only [hExp,Real.exp_pos (-1),
      mul_pos (sub_pos.mpr hExp) (by positivity : 0 < 1+Real.exp (-1))]
  exact fun hRoot => hN.ne (normSq_eq_one_of_nonreal_monodromy_root M hDet μ hIm hRoot)

end PeriodicAcoustic.Class69
