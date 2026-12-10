import PeriodicAcoustic.R093ChirpedContour
import Mathlib.Analysis.Real.Sqrt

/-! Cubic entire Floquet growth implies the axial (3/2)-power cell tail. -/

noncomputable section

namespace PeriodicAcoustic.S07A

open R093

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem norm_horizontalFourierCoefficient_le (f : ℂ → V) (s : ℝ) (n : ℤ) {M : ℝ}
    (hM : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖f (vertical x s)‖ ≤ M) :
    ‖horizontalFourierCoefficient f s n‖ ≤ M := by
  unfold horizontalFourierCoefficient
  simpa only [sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) (fun x hx => by
        have hre : (-(n : ℂ) * (2*Real.pi*Complex.I) * (x : ℂ)).re = 0 := by
          simp [Complex.mul_re,Complex.mul_im]
        rw [norm_smul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
        exact hM x hx)

/-- Optimizing the contour displacement produces an explicit axial decay
constant `π * sqrt (π / D)` for a cubic Floquet growth bound of coefficient `D`. -/
theorem cubicFloquetGrowth_axialTail (f : ℂ → V) (hf : Differentiable ℂ f)
    (hp : ∀ z : ℂ, f (z+1) = f z) {C D : ℝ} (hD : 0 < D)
    (hGrowth : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ s : ℝ,
      ‖f (vertical x s)‖ ≤ C * Real.exp (D*|s|^3)) (n : ℤ) :
    ‖horizontalFourierCoefficient f 0 n‖ ≤
      C * Real.exp (-(Real.pi * Real.sqrt (Real.pi / D)) * |(n : ℝ)| * Real.sqrt |(n : ℝ)|) := by
  let a := |(n : ℝ)|
  let r := Real.sqrt (Real.pi / D) * Real.sqrt a
  let s := if 0 ≤ (n : ℝ) then -r else r
  have hr : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsAbs : |s| = r := by
    by_cases h : 0 ≤ (n : ℝ) <;> simp [s,h,abs_of_nonneg hr]
  have hsProduct : s * (n : ℝ) = -r * a := by
    by_cases h : 0 ≤ (n : ℝ)
    · simp [s,h,a,abs_of_nonneg h]
    · simp [s,h,a,abs_of_neg (lt_of_not_ge h)]
  have hScale : D * r^2 = Real.pi*a := by
    have ha : 0 ≤ a := abs_nonneg _
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le hD.le), Real.sq_sqrt ha]
    field_simp
  have hShift := horizontalFourierCoefficient_shift f (w := |s|+1) s
    (by linarith) hf.differentiableOn (fun z _ => hp z) n
  have hM := norm_horizontalFourierCoefficient_le f s n (fun x hx => hGrowth x hx s)
  have hProd : Real.exp (-(2*Real.pi*s)*(n : ℝ)) *
      ‖horizontalFourierCoefficient f 0 n‖ ≤ C * Real.exp (D*|s|^3) := by
    rw [hShift,norm_smul] at hM
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hM
  have hj : ‖horizontalFourierCoefficient f 0 n‖ ≤
      C * Real.exp (D*|s|^3) / Real.exp (-(2*Real.pi*s)*(n : ℝ)) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hProd)
  rw [div_eq_mul_inv,← Real.exp_neg,mul_assoc,← Real.exp_add] at hj
  have hexp : D*|s|^3 + -(-(2*Real.pi*s)*(n : ℝ)) =
      -(Real.pi * Real.sqrt (Real.pi / D))*a*Real.sqrt a := by
    rw [hsAbs,show -(-(2*Real.pi*s)*(n : ℝ)) = 2*Real.pi*(s*(n : ℝ)) by ring,hsProduct]
    calc
      _ = (D*r^2)*r - 2*Real.pi*r*a := by ring
      _ = _ := by rw [hScale]; simp only [r]; ring
  rw [hexp] at hj
  exact hj

end PeriodicAcoustic.S07A
