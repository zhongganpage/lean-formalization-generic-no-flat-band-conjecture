import PeriodicAcoustic.Class21GaugeHop
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Exact fast repetition of the periodic axial Riccati primitives.
The semiclassical parameter multiplies by the winding, whereas the
angular derivatives of the centered primitive divide by it. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class22

def fastGauge (F : ℝ → ℂ → (Fin 2 → ℂ) → ℂ)
    (N : ℕ) (h : ℝ) (z : ℂ) (ξ : Fin 2 → ℂ) : ℂ :=
  (N : ℂ)⁻¹ * F ((N : ℝ)*h) ((N : ℂ)*z) ξ

theorem natScale_im_abs_lt_of_im_abs_lt_div
    {N : ℕ} (hN : 0 < N) {w : ℝ} {z : ℂ} (hz : |z.im| < w/(N:ℝ)) :
    |(((N : ℂ)*z).im)| < w := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,
    abs_mul,abs_of_nonneg hNR.le]
  exact mul_comm (N : ℝ) |z.im| ▸ (lt_div_iff₀ hNR).mp hz

theorem fastGauge_periodic (F : ℝ → ℂ → (Fin 2 → ℂ) → ℂ)
    (N : ℕ) (h : ℝ) (ξ : Fin 2 → ℂ)
    (hF : Function.Periodic (fun z => F ((N : ℝ)*h) z ξ) 1) :
    Function.Periodic (fun z => fastGauge F N h z ξ) 1 := by
  intro z
  dsimp only [fastGauge]
  rw [mul_add,mul_one]
  have he := (hF.nsmul N) ((N : ℂ)*z)
  simpa only [nsmul_eq_mul,mul_one] using congrArg (fun v : ℂ => (N : ℂ)⁻¹*v) he

theorem fastGauge_axial_hasDerivAt
    (F : ℝ → ℂ → (Fin 2 → ℂ) → ℂ) {N : ℕ} (hN : 0 < N)
    (h : ℝ) (z : ℂ) (ξ : Fin 2 → ℂ) (g : ℂ)
    (hF : HasDerivAt (fun w => F ((N : ℝ)*h) w ξ) g ((N : ℂ)*z)) :
    HasDerivAt (fun w => fastGauge F N h w ξ) g z := by
  have hScale : HasDerivAt (fun w : ℂ => (N : ℂ)*w) (N : ℂ) z := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id z).const_mul (N : ℂ)
  have hd := (hF.comp z hScale).const_mul (N : ℂ)⁻¹
  have hC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he : (N : ℂ)⁻¹*(g*(N : ℂ)) = g := by field_simp
  rwa [he] at hd

theorem fastGauge_momentum_hasFDerivAt
    (F : ℝ → ℂ → (Fin 2 → ℂ) → ℂ) (N : ℕ) (h : ℝ) (z : ℂ)
    (ξ : Fin 2 → ℂ) (D : (Fin 2 → ℂ) →L[ℂ] ℂ)
    (hF : HasFDerivAt (F ((N : ℝ)*h) ((N : ℂ)*z)) D ξ) :
    HasFDerivAt (fastGauge F N h z) ((N : ℂ)⁻¹ • D) ξ := hF.const_smul (N : ℂ)⁻¹

theorem fastGauge_momentum_cap
    {N : ℕ} (hN : 0 < N) (D : (Fin 2 → ℂ) →L[ℂ] ℂ) (c : Fin 2 → ℂ) {K : ℝ}
    (hD : 2*Real.pi*|(D c).re| ≤ K) :
    2*Real.pi*|(((N : ℂ)⁻¹ • D) c).re| ≤ K/(N : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have he : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [he,smul_apply,smul_eq_mul,Complex.re_ofReal_mul,
    abs_mul,abs_of_nonneg (inv_nonneg.mpr hNR.le)]
  rw [show 2*Real.pi*((N : ℝ)⁻¹*|(D c).re|) = (2*Real.pi*|(D c).re|)/(N : ℝ) by
    rw [div_eq_mul_inv]; ring]
  exact div_le_div_of_nonneg_right hD hNR.le

theorem norm_fastGaugeHop_le
    (F : ℝ → ℂ → (Fin 2 → ℂ) → ℂ) {N : ℕ} (hN : 0 < N) (z : ℂ)
    (D : ℝ → (Fin 2 → ℂ) →L[ℂ] ℂ) (ξ : Fin 2 → ℂ)
    (h d₀ : ℝ) (hh : 0 < h) (hd₀ : 0 < d₀) (d K : Fin 2 → ℝ)
    (hd : ∀ j, 0 ≤ d j) (g : Fin 2 → ℤ)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (F ((N : ℝ)*h) ((N : ℂ)*z))
      (D t) (Class21.transverseHopPath ξ h d g t))
    (hCap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 2*Real.pi*|(D t (Pi.single j (1 : ℂ))).re| ≤ K j) :
    ‖Complex.exp ((fastGauge F N h z ξ -
      fastGauge F N h z (ξ - Class21.scaledTransverseHop h d g)) / ((h*d₀ : ℝ) : ℂ))‖ ≤
      Real.exp (Class21.gaugeAngularCost d₀ d (fun j => K j/(N : ℝ)) g) :=
  Class21.norm_gaugeHop_le (fastGauge F N h z) (fun t => (N : ℂ)⁻¹ • D t)
    ξ h d₀ hh hd₀ d (fun j => K j/(N : ℝ)) hd g
    (fun t ht => fastGauge_momentum_hasFDerivAt F N h z _ (D t) (hDiff t ht))
    (fun t ht j => fastGauge_momentum_cap hN (D t) _ (hCap t ht j))

theorem fastPeriodicAverage (g : ℝ → ℂ) (hg : Continuous g) (hPeriod : Function.Periodic g 1)
    {N : ℕ} (hN : 0 < N) :
    (∫ t in (0:ℝ)..1, g ((N : ℝ)*t)) = ∫ t in (0:ℝ)..1, g t := by
  have hNR : (0 : ℝ) ≠ N := by exact_mod_cast (Ne.symm hN.ne')
  rw [intervalIntegral.integral_comp_mul_left g hNR.symm, mul_zero,mul_one]
  have h := hPeriod.intervalIntegral_add_zsmul_eq (N : ℤ) 0
    (fun x y => hg.intervalIntegrable x y)
  simp only [Int.cast_natCast,zero_add,zsmul_eq_mul,mul_one] at h
  rw [h]
  let I : ℂ := ∫ t in (0:ℝ)..1, g t
  change (((N : ℝ)⁻¹ : ℝ) : ℂ)*(((N : ℤ) : ℂ)*I) = I
  have hC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Complex.ofReal_inv,Complex.ofReal_natCast,Int.cast_natCast,← mul_assoc,inv_mul_cancel₀ hC,one_mul]

end PeriodicAcoustic.Class22
