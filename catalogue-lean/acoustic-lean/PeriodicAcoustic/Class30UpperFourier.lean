import PeriodicAcoustic.Class30UpperContour

/-! Negative modes of a bounded holomorphic upper-half-plane profile vanish. -/

noncomputable section

open MeasureTheory Complex Set
open scoped Interval

namespace PeriodicAcoustic.Class30

theorem norm_upper_stripFourierIntegral_le
    (f : ℂ → ℂ) (ε s M : ℝ) (hε : 0 < ε) (hs : 0 ≤ s)
    (hf : DifferentiableOn ℂ f {z : ℂ | -ε < z.im})
    (hp : ∀ z : ℂ, -ε < z.im → f (z+1) = f z)
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M) (n : ℤ) :
    ‖Class70.stripFourierIntegral f n‖ ≤ M*Real.exp (2*Real.pi*(n : ℝ)*s) := by
  let c : ℂ := -(n : ℂ)*(2*Real.pi*Complex.I)
  let F : ℂ → ℂ := fun z => f z*Complex.exp (c*z)
  have hC : Complex.exp c = 1 := by
    simpa only [c,Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-n)
  have he : Differentiable ℂ (fun z : ℂ => Complex.exp (c*z)) := by fun_prop
  have hF : DifferentiableOn ℂ F {z : ℂ | -ε < z.im} := hf.mul he.differentiableOn
  have hFP (z : ℂ) (hz : -ε < z.im) : F (z+1) = F z := by
    simp only [F,hp z hz,mul_add,mul_one,Complex.exp_add,hC]
  change ‖∫ x : ℝ in 0..1, F (x : ℂ)‖ ≤ _
  rw [periodicUpperHalfPlane_integral_eq_shift F ε s hε hs hF hFP]
  have hPoint (x : ℝ) : ‖F ((x : ℂ)+(s : ℂ)*Complex.I)‖ ≤
      M*Real.exp (2*Real.pi*(n : ℝ)*s) := by
    let z := (x : ℂ)+(s : ℂ)*Complex.I
    have hz : z.im = s := by simp [z,Complex.add_im,Complex.mul_im]
    have hc : (c*z).re = 2*Real.pi*(n : ℝ)*s := by
      simp only [c,Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
        Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,hz]
      ring
    change ‖f z*Complex.exp (c*z)‖ ≤ _
    rw [norm_mul,Complex.norm_exp,hc]
    exact mul_le_mul_of_nonneg_right (hM z (by rw [hz]; exact hs)) (Real.exp_nonneg _)
  simpa only [sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (fun x _ => hPoint x)

theorem stripFourierIntegral_eq_zero_of_negative
    (f : ℂ → ℂ) (ε M : ℝ) (hε : 0 < ε) (hM₀ : 0 ≤ M)
    (hf : DifferentiableOn ℂ f {z : ℂ | -ε < z.im})
    (hp : ∀ z : ℂ, -ε < z.im → f (z+1) = f z)
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M) (n : ℤ) (hn : n < 0) :
    Class70.stripFourierIntegral f n = 0 := by
  by_contra hne
  let d := ‖Class70.stripFourierIntegral f n‖
  have hd : 0 < d := norm_pos_iff.mpr hne
  let b := -(2*Real.pi*(n : ℝ))
  have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
  have hb : 0 < b := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hn')
  let x := M/d+1
  have hx : 0 < x := by unfold x; positivity
  let s := x/b
  have hs : 0 ≤ s := (div_pos hx hb).le
  have hbS : b*s = x := by
    dsimp only [s]
    field_simp [hb.ne']
  have hexp : 2*Real.pi*(n : ℝ)*s = -x := by
    calc
      _ = -(b*s) := by dsimp [b]; ring
      _ = _ := by rw [hbS]
  have hBound : d ≤ M/Real.exp x := by
    have h := norm_upper_stripFourierIntegral_le f ε s M hε hs hf hp hM n
    simpa only [d,hexp,Real.exp_neg,div_eq_mul_inv] using h
  have hcut : M/Real.exp x ≤ M/(x+1) :=
    div_le_div_of_nonneg_left hM₀ (by positivity) (Real.add_one_le_exp x)
  have hdrop : M/(x+1) < d := by
    apply (div_lt_iff₀ (by positivity : 0 < x+1)).mpr
    change M < d*(M/d+1+1)
    rw [mul_add,mul_add,mul_one,(show d*(M/d) = M by field_simp [hd.ne'])]
    linarith
  exact (not_lt_of_ge hBound) (hcut.trans_lt hdrop)

end PeriodicAcoustic.Class30
