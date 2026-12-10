import PeriodicAcoustic.Class70StripFourierBox
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Anisotropic exponential decay from a fixed complex product strip. -/

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem stripBoxIntegral_eq_shift
    (F : (Fin 3 → ℂ) → ℂ) (w s : Fin 3 → ℝ) (hs : ∀ i, |s i| < w i)
    (hF : AnalyticOnNhd ℂ F (coordinateStrip w))
    (hPer : ∀ i z, z ∈ coordinateStrip w → F (z+Pi.single i 1) = F z) :
    stripBoxIntegral F 0 = stripBoxIntegral F s := by
  let p : Fin 3 → ℝ := ![s 0,0,0]
  let q : Fin 3 → ℝ := ![s 0,s 1,0]
  have h₀ (i : Fin 3) : |(0 : ℝ)| < w i := by rw [abs_zero]; exact (abs_nonneg _).trans_lt (hs i)
  have hp (i : Fin 3) : |p i| < w i := by
    fin_cases i
    · exact hs 0
    · exact h₀ 1
    · exact h₀ 2
  have hq (i : Fin 3) : |q i| < w i := by
    fin_cases i
    · exact hs 0
    · exact hs 1
    · exact h₀ 2
  have h1 := stripBoxIntegral_shift_coordinate F w 0 p 0 h₀ hp rfl
    (fun j hj => by fin_cases j <;> simp_all [p]) hF (hPer 0)
  have h2 := stripBoxIntegral_shift_coordinate F w p q 1 hp hq rfl
    (fun j hj => by fin_cases j <;> simp_all [p,q]) hF (hPer 1)
  have h3 := stripBoxIntegral_shift_coordinate F w q s 2 hq hs rfl
    (fun j hj => by fin_cases j <;> simp_all [q]) hF (hPer 2)
  exact h1.trans (h2.trans h3)

def stripFourierExponent (n : Fin 3 → ℤ) (z : Fin 3 → ℂ) : ℂ :=
  ∑ j, -(n j : ℂ)*(2*Real.pi*Complex.I)*z j

def stripBoxFourierIntegral (f : (Fin 3 → ℂ) → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  stripBoxIntegral (fun z => f z*Complex.exp (stripFourierExponent n z)) 0

/-- Independent contour heights give the product exponent with the
full width of each coordinate, for every integer Fourier label. -/
theorem norm_stripBoxFourierIntegral_le
    (f : (Fin 3 → ℂ) → ℂ) (w ρ : Fin 3 → ℝ) (M : ℝ)
    (hρ : ∀ j, 0 ≤ ρ j) (hWidth : ∀ j, ρ j < w j)
    (hf : AnalyticOnNhd ℂ f (coordinateStrip w))
    (hPer : ∀ i z, z ∈ coordinateStrip w → f (z+Pi.single i 1) = f z)
    (hM : ∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) → ‖f z‖ ≤ M)
    (n : Fin 3 → ℤ) :
    ‖stripBoxFourierIntegral f n‖ ≤ M*Real.exp (-(∑ j, (2*Real.pi)*ρ j*|(n j : ℝ)|)) := by
  classical
  let c (j : Fin 3) : ℂ := -(n j : ℂ)*(2*Real.pi*Complex.I)
  let F := fun z => f z*Complex.exp (stripFourierExponent n z)
  let s (j : Fin 3) := if 0 ≤ n j then -ρ j else ρ j
  have hs (j : Fin 3) : |s j| = ρ j := by
    by_cases h : 0 ≤ n j <;> simp [s,h,abs_of_nonneg (hρ j)]
  have hsProd (j : Fin 3) : (n j : ℝ)*s j = -|(n j : ℝ)| * ρ j := by
    by_cases hn : 0 ≤ n j
    · have h : 0 ≤ (n j : ℝ) := by exact_mod_cast hn
      simp [s,hn,abs_of_nonneg h,mul_neg,neg_mul]
    · have h : (n j : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hn)
      simp [s,hn,abs_of_nonpos h]
  have hF : AnalyticOnNhd ℂ F (coordinateStrip w) := by
    intro z hz
    have h : AnalyticAt ℂ (stripFourierExponent n) z := by
      apply Finset.analyticAt_fun_sum
      intro j _
      exact analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt z)
    exact (hf z hz).mul h.cexp'
  have hFP (i : Fin 3) (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) : F (z+Pi.single i 1) = F z := by
    have he : stripFourierExponent n (z+Pi.single i 1) = stripFourierExponent n z+c i := by
      let e : Fin 3 → ℂ := Pi.single i 1
      change (∑ j, c j*(z j+e j)) = (∑ j, c j*z j)+c i
      simp only [mul_add,Finset.sum_add_distrib]
      congr 1
      calc
        (∑ j, c j*e j) = ∑ j : Fin 3, if j = i then c i else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : j = i <;> simp [e,h]
        _ = _ := by simp
    have hUnit : Complex.exp (c i) = 1 := by
      simpa only [c,Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-n i)
    simp only [F,hPer i z hz,he,Complex.exp_add,hUnit,mul_one]
  have hBox := stripBoxIntegral_eq_shift F w s (fun j => (hs j).trans_lt (hWidth j)) hF hFP
  change ‖stripBoxIntegral F 0‖ ≤ _
  rw [hBox]
  have hPoint (x : Fin 3 → ℝ) : ‖F (stripHeightLift s x)‖ ≤
      M*Real.exp (-(∑ j, (2*Real.pi)*ρ j*|(n j : ℝ)|)) := by
    let z := stripHeightLift s x
    have hz (j : Fin 3) : (z j).im = s j := stripHeightLift_im s x j
    have hRe (j : Fin 3) : (c j*z j).re = (2*Real.pi)*((n j : ℝ)*s j) := by
      simp only [c,Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
        Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        Complex.re_ofNat,Complex.im_ofNat,hz]
      ring
    have hExp : (stripFourierExponent n z).re = -(∑ j, (2*Real.pi)*ρ j*|(n j : ℝ)|) := by
      change (∑ j, c j*z j).re = _
      simp only [Fin.sum_univ_three,Complex.add_re,hRe,hsProd]
      ring
    change ‖f z*Complex.exp (stripFourierExponent n z)‖ ≤ _
    rw [norm_mul,Complex.norm_exp,hExp]
    exact mul_le_mul_of_nonneg_right (hM z (fun j => by rw [hz,hs])) (Real.exp_nonneg _)
  simpa only [stripBoxIntegral,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : Fin 3 => stripUnitIntervalMeasure))
      (Eventually.of_forall hPoint)

end PeriodicAcoustic.Class70
