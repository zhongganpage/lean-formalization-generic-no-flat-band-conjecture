import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The reciprocal average of an axial cosine coefficient. The geometric
Fourier series and Parseval give the exact value without improper integration. -/

noncomputable section

open AddCircle MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class49

private abbrev C₁ := AddCircle (1 : ℝ)

private theorem fourier_two_mul (n : ℕ) (x : C₁) :
    fourier (2 * (n : ℤ)) x = fourier (2 : ℤ) x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, fourier_add, ih, pow_succ]

private theorem fourier_two_norm (x : C₁) : ‖fourier (2 : ℤ) x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private abbrev haar : Measure C₁ := AddCircle.haarAddCircle

private def geometricWave (r : ℝ) (n : ℕ) : C(C₁, ℂ) :=
  (((-r)^n : ℝ) : ℂ) • fourier (2 * (n : ℤ))

private theorem geometricWave_summable (r : ℝ) (hr : |r| < 1) : Summable (geometricWave r) := by
  apply (hasSum_geometric_of_abs_lt_one (r := |r|) (by simpa only [abs_abs] using hr)).summable.of_norm_bounded
    (f := geometricWave r)
  intro n
  simp only [geometricWave, norm_smul, Complex.norm_real, abs_pow, abs_neg, fourier_norm, mul_one,
    Real.norm_eq_abs]
  exact le_rfl

private def geometricSum (r : ℝ) : C(C₁, ℂ) := ∑' n : ℕ, geometricWave r n

private theorem geometricSum_apply (r : ℝ) (hr : |r| < 1) (x : C₁) :
    geometricSum r x = (1 + (r : ℂ) * fourier (2 : ℤ) x)⁻¹ := by
  let eval : C(C₁, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  have hs := eval.hasSum (geometricWave_summable r hr).hasSum
  have hn : ‖(-(r : ℂ)) * fourier (2 : ℤ) x‖ < 1 := by
    simpa only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, fourier_two_norm, mul_one] using hr
  have hh := hasSum_geometric_of_norm_lt_one hn
  simp only [mul_pow] at hh
  apply HasSum.unique hs
  simpa only [eval, ContinuousMap.evalCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, geometricWave, ContinuousMap.smul_apply, smul_eq_mul, fourier_two_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, neg_mul, sub_neg_eq_add] using hh

private theorem geometricSum_norm_sq (r : ℝ) (hr : |r| < 1) :
    ‖ContinuousMap.toLp 2 haar ℂ (geometricSum r)‖ ^ 2 = (1 - r ^ 2)⁻¹ := by
  let T : C(C₁, ℂ) →L[ℂ] Lp ℂ 2 haar := ContinuousMap.toLp 2 haar ℂ
  let v (n : ℕ) := fourierLp (T := 1) 2 (2 * (n : ℤ))
  have hv : Orthonormal ℂ v := (orthonormal_fourier (T := 1)).comp (fun n : ℕ => 2 * (n : ℤ))
    (fun n m h => by exact_mod_cast (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h))
  let c (n : ℕ) : ℂ := (((-r)^n : ℝ) : ℂ)
  have hs : HasSum (fun n => c n • v n) (T (geometricSum r)) := by
    have ht := T.hasSum (geometricWave_summable r hr).hasSum
    change HasSum (fun n => T (c n • fourier (2 * (n : ℤ)))) (T (geometricSum r)) at ht
    simp only [map_smul] at ht
    exact ht
  have hlim := (continuous_norm.pow 2).tendsto (T (geometricSum r)) |>.comp hs
  have hsq : ∀ S : Finset ℕ, ‖∑ n ∈ S, c n • v n‖ ^ 2 = ∑ n ∈ S, (r ^ 2)^n := by
    intro S
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv.inner_sum]
    change (∑ n ∈ S, conj (c n) * c n).re = _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [c]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← mul_pow, neg_mul_neg, ← pow_two]
  change Tendsto (fun S : Finset ℕ => ‖∑ n ∈ S, c n • v n‖ ^ 2) atTop
    (𝓝 (‖T (geometricSum r)‖ ^ 2)) at hlim
  simp_rw [hsq] at hlim
  have hgeom := hasSum_geometric_of_abs_lt_one (r := r ^ 2) (show |r ^ 2| < 1 by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hr (by decide))
  exact tendsto_nhds_unique hlim hgeom

private theorem norm_sq_character_factor (r : ℝ) (x : C₁) :
    ‖1 + (r : ℂ) * fourier (2 : ℤ) x‖ ^ 2 =
      1 + 2*r*(fourier (2 : ℤ) x).re + r ^ 2 := by
  have hn : (fourier (2 : ℤ) x).re ^ 2 + (fourier (2 : ℤ) x).im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, fourier_two_norm, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, add_zero, zero_add]
  simp only [← pow_two]
  nlinarith only [congrArg (fun r₀ : ℝ => r ^ 2 * r₀) hn]

theorem cosineFactor_resistance (r : ℝ) (hr : |r| < 1) :
    (∫ x : C₁, (1 + 2*r*(fourier (2 : ℤ) x).re + r^2)⁻¹ ∂haar) = (1 - r^2)⁻¹ := by
  let g := geometricSum r
  let T : C(C₁, ℂ) →L[ℂ] Lp ℂ 2 haar := ContinuousMap.toLp 2 haar ℂ
  have h : ‖T g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂haar := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ContinuousMap.inner_toLp]
    change (∫ x, inner ℂ (g x) (g x) ∂haar).re = _
    simp only [RCLike.inner_apply', ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      integral_complex_ofReal, Complex.ofReal_re]
  have he (x : C₁) : ‖g x‖ ^ 2 = (1 + 2*r*(fourier (2 : ℤ) x).re + r^2)⁻¹ := by
    rw [geometricSum_apply r hr x, norm_inv, inv_pow, norm_sq_character_factor]
  rw [← integral_congr_ae (Filter.Eventually.of_forall he), ← h]
  exact geometricSum_norm_sq r hr

theorem class49_circle_resistance :
    (∫ x : C₁, (1 + (49/50 : ℝ) * (fourier (2 : ℤ) x).re)⁻¹ ∂haar) = 50 / √99 := by
  let y := √(99 : ℝ)
  let r := 49 / (50 + y)
  have hy : 0 < y := Real.sqrt_pos.2 (by norm_num)
  have hy2 : y ^ 2 = 99 := Real.sq_sqrt (by norm_num)
  have hd : 0 < 50 + y := by positivity
  have hr : |r| < 1 := by
    rw [abs_of_nonneg (show 0 ≤ r by dsimp only [r]; positivity)]
    apply (div_lt_one hd).mpr
    linarith
  have hplus : 1 + r^2 = 100/(50+y) := by
    dsimp only [r]
    field_simp
    nlinarith only [hy2]
  have hminus : 1 - r^2 = (2*y)/(50+y) := by
    dsimp only [r]
    field_simp
    nlinarith only [hy2]
  have hcoeff : (1 + r^2)*(49/50) = 2*r := by
    rw [hplus]
    dsimp only [r]
    ring
  have hpoint (x : C₁) : (1 + (49/50 : ℝ) * (fourier (2 : ℤ) x).re)⁻¹ =
      (1+r^2) * (1 + 2*r*(fourier (2 : ℤ) x).re + r^2)⁻¹ := by
    have he : 1 + 2*r*(fourier (2 : ℤ) x).re + r^2 =
        (1+r^2)*(1 + (49/50 : ℝ) * (fourier (2 : ℤ) x).re) := by
      rw [mul_add, mul_one, ← mul_assoc, hcoeff]
      ring
    rw [he, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
  simp_rw [hpoint]
  rw [integral_const_mul, cosineFactor_resistance r hr, ← div_eq_mul_inv, hplus, hminus]
  change 100 / (50 + y) / (2 * y / (50 + y)) = 50 / y
  field_simp [hy.ne', hd.ne']
  norm_num

end PeriodicAcoustic.Class49
