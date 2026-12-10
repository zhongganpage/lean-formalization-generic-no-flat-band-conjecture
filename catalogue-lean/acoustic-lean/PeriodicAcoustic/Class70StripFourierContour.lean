import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! Exponential decay of Fourier coefficients from a bounded periodic
holomorphic strip, by an exact horizontal contour translation. -/

noncomputable section

open Set MeasureTheory Complex
open scoped Interval

namespace PeriodicAcoustic.Class70

private lemma abs_le_of_mem_uIcc_zero {y s : ℝ} (hy : y ∈ uIcc 0 s) :
    |y| ≤ |s| := by
  rcases le_total 0 s with hs | hs
  · rw [uIcc_of_le hs] at hy
    rw [abs_of_nonneg hy.1,abs_of_nonneg hs]
    exact hy.2
  · rw [uIcc_of_ge hs] at hy
    rw [abs_of_nonpos hy.2,abs_of_nonpos hs]
    exact neg_le_neg hy.1

theorem periodicStrip_intervalIntegral_eq_shift
    (f : ℂ → ℂ) (w s : ℝ) (hs : |s| < w)
    (hf : DifferentiableOn ℂ f {z | |z.im| < w})
    (hp : ∀ z : ℂ, |z.im| < w → f (z+1) = f z) :
    (∫ x : ℝ in 0..1, f (x : ℂ)) =
      ∫ x : ℝ in 0..1, f ((x : ℂ)+(s : ℂ)*Complex.I) := by
  let z₀ : ℂ := ⟨0,0⟩
  let z₁ : ℂ := ⟨1,s⟩
  have hD : DifferentiableOn ℂ f (uIcc z₀.re z₁.re ×ℂ uIcc z₀.im z₁.im) := by
    intro z hz
    have hIm : z.im ∈ uIcc 0 s := hz.2
    exact (hf z ((abs_le_of_mem_uIcc_zero hIm).trans_lt hs)).mono (fun y hy =>
      (abs_le_of_mem_uIcc_zero hy.2).trans_lt hs)
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₀ z₁ hD
  have hv : (∫ y : ℝ in 0..s, f (1+(y : ℂ)*Complex.I)) =
      ∫ y : ℝ in 0..s, f ((y : ℂ)*Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    change f (1+(y : ℂ)*Complex.I) = f ((y : ℂ)*Complex.I)
    rw [add_comm 1]
    apply hp
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,
      Complex.I_re,mul_zero,add_zero] using (abs_le_of_mem_uIcc_zero hy).trans_lt hs
  change (∫ x : ℝ in 0..1, f ((x : ℂ)+(0 : ℝ)*Complex.I)) -
    (∫ x : ℝ in 0..1, f ((x : ℂ)+(s : ℂ)*Complex.I)) +
    Complex.I • (∫ y : ℝ in 0..s, f (1+(y : ℂ)*Complex.I)) -
    Complex.I • (∫ y : ℝ in 0..s, f (0+(y : ℂ)*Complex.I)) = 0 at h
  simpa only [Complex.ofReal_zero,zero_mul,add_zero,zero_add,hv,add_sub_cancel_right,sub_eq_zero] using h

def stripFourierIntegral (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  ∫ x : ℝ in 0..1, f (x : ℂ)*Complex.exp (-(n : ℂ)*(2*Real.pi*Complex.I)*(x : ℂ))

theorem norm_stripFourierIntegral_le
    (f : ℂ → ℂ) (w ρ M : ℝ) (hρ : 0 ≤ ρ) (hWidth : ρ < w)
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < w})
    (hp : ∀ z : ℂ, |z.im| < w → f (z+1) = f z)
    (hM : ∀ z : ℂ, |z.im| ≤ ρ → ‖f z‖ ≤ M) (n : ℤ) :
    ‖stripFourierIntegral f n‖ ≤ M*Real.exp (-(2*Real.pi*|(n : ℝ)| * ρ)) := by
  let s := if 0 ≤ n then -ρ else ρ
  have hs : |s| = ρ := by
    by_cases hn : 0 ≤ n <;> simp [s,hn,abs_of_nonneg hρ]
  let c : ℂ := -(n : ℂ)*(2*Real.pi*Complex.I)
  let F := fun z : ℂ => f z*Complex.exp (c*z)
  have hC : Complex.exp c = 1 := by
    simpa only [c,Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-n)
  have hF : DifferentiableOn ℂ F {z | |z.im| < w} := by
    intro z hz
    have h : Differentiable ℂ (fun t : ℂ => Complex.exp (c*t)) := by fun_prop
    exact (((hf z hz).differentiableAt).mul (h z)).differentiableWithinAt
  have hFP (z : ℂ) (hz : |z.im| < w) : F (z+1) = F z := by
    simp only [F,hp z hz,mul_add,mul_one,Complex.exp_add,hC]
  have hShift := periodicStrip_intervalIntegral_eq_shift F w s (hs.trans_lt hWidth) hF hFP
  change ‖∫ x : ℝ in 0..1, F (x : ℂ)‖ ≤ _
  rw [hShift]
  have hsProd : (n : ℝ)*s = -|(n : ℝ)| * ρ := by
    by_cases hn : 0 ≤ n
    · have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn
      simp [s,hn,abs_of_nonneg hn',mul_neg,neg_mul]
    · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hn)
      simp [s,hn,abs_of_nonpos hn']
  have hPoint (x : ℝ) : ‖F ((x : ℂ)+(s : ℂ)*Complex.I)‖ ≤
      M*Real.exp (-(2*Real.pi*|(n : ℝ)| * ρ)) := by
    let z : ℂ := (x : ℂ)+(s : ℂ)*Complex.I
    have hz : z.im = s := by simp [z,Complex.add_im,Complex.mul_im]
    have hc : (c*z).re = -(2*Real.pi*|(n : ℝ)| * ρ) := by
      simp only [c,Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
        Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,hz]
      calc
        _ = (2*Real.pi)*((n : ℝ)*s) := by ring
        _ = _ := by rw [hsProd]; ring
    change ‖f z*Complex.exp (c*z)‖ ≤ _
    rw [norm_mul,Complex.norm_exp,hc]
    exact mul_le_mul_of_nonneg_right (hM z (by rw [hz,hs])) (Real.exp_nonneg _)
  simpa only [sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (fun x _ => hPoint x)

end PeriodicAcoustic.Class70
