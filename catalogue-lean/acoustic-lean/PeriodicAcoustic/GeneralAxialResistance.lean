import PeriodicAcoustic.AxialResistanceFibre
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The resistance lower bound without symmetry of the weight. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace PeriodicAcoustic.AxialResistance

local notation "μ₁" => (AddCircle.haarAddCircle : Measure Circle1)

private theorem unit_integral (F : Circle1 → ℝ) :
    (∫ t in (0:ℝ)..1, F t) = ∫ t, F t ∂μ₁ := by
  have h := AddCircle.intervalIntegral_preimage (1:ℝ) 0 F
  simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using h

private theorem arc_oscillation (f d : ℝ → ℝ) (hd : Continuous d)
    (hder : ∀ t, HasDerivAt f (d t) t) (hclose : f 1 = f 0)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    2*|f t-f s| ≤ ∫ z in (0:ℝ)..1, |d z| := by
  have hp (a b : ℝ) (hab : a ≤ b) : |f b-f a| ≤ ∫ z in a..b, |d z| := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun t _ => hder t) (hd.intervalIntegrable _ _)
    rw [← h]
    exact intervalIntegral.norm_integral_le_integral_norm (f := d) hab
  wlog hst : s ≤ t generalizing s t
  · simpa only [abs_sub_comm (f t) (f s)] using this ht hs (le_of_not_ge hst)
  have h₁ := hp s t hst
  have h₂ := hp 0 s hs.1
  have h₃ := hp t 1 ht.2
  have htri := abs_sub_le (f s) (f 0) (f t)
  rw [abs_sub_comm (f s) (f t)] at htri
  rw [hclose] at h₃
  have h₄ := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hd.abs.intervalIntegrable 0 s)
    (hd.abs.intervalIntegrable s t)
  have h₅ := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hd.abs.intervalIntegrable 0 t)
    (hd.abs.intervalIntegrable t 1)
  linarith only [h₁,h₂,h₃,htri,h₄,h₅]

private theorem rep_unit (x : Circle1) : ∃ t ∈ Icc (0:ℝ) 1, (t : Circle1) = x := by
  have h := AddCircle.coe_image_Icc_eq (1:ℝ) 0
  rw [zero_add] at h
  exact (show x ∈ ((↑) : ℝ → Circle1) '' Icc 0 1 by rw [h]; exact mem_univ x)

/-- On the unit circle, four times the standard deviation of a real
mean-zero function is bounded by the total variation of one full period. -/
private theorem variation_mean_zero (f d : Circle1 → ℝ) (hf : Continuous f)
    (hd : Continuous d) (hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f s) (d t) t)
    (hm : (∫ t, f t ∂μ₁) = 0) :
    16 * (∫ t, (f t)^2 ∂μ₁) ≤ (∫ t, |d t| ∂μ₁)^2 := by
  obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Circle1).Nonempty) hf.continuousOn
  obtain ⟨y, _, hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set Circle1).Nonempty) hf.continuousOn
  obtain ⟨s,hs,hsx⟩ := rep_unit x
  obtain ⟨t,ht,hty⟩ := rep_unit y
  have hosc := arc_oscillation (fun z : ℝ => f z) (fun z : ℝ => d z)
    (hd.comp (AddCircle.continuous_mk' 1)) hder (by rw [AddCircle.coe_period, AddCircle.coe_zero])
    hs ht
  rw [hsx, hty, abs_of_nonneg (sub_nonneg.mpr (hmin (mem_univ y))),
    unit_integral (fun z => |d z|)] at hosc
  have hi (g : Circle1 → ℝ) (hg : Continuous g) : Integrable g μ₁ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvar : (∫ t, (f t)^2 ∂μ₁) ≤ -(f x * f y) := by
    have h := integral_mono (hi _ (hf.pow 2))
      ((hi _ (hf.const_mul (f x+f y))).sub (integrable_const (f x * f y))) (fun z => by
        have h₀ : 0 ≤ (f z - f x) * (f y - f z) :=
          mul_nonneg (sub_nonneg.mpr (hmin (mem_univ z))) (sub_nonneg.mpr (hmax (mem_univ z)))
        change (f z)^2 ≤ (f x + f y)*f z - f x*f y
        nlinarith only [h₀])
    change (∫ z, (f z)^2 ∂μ₁) ≤ ∫ z, (f x + f y)*f z - f x*f y ∂μ₁ at h
    rw [integral_sub (hi (fun z => (f x + f y)*f z) (hf.const_mul _)) (integrable_const _), integral_const_mul, hm, mul_zero,
      integral_const, probReal_univ, one_smul, zero_sub] at h
    exact h
  have hsq := (sq_le_sq₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr (hmin (mem_univ y))))
    (integral_nonneg fun z => abs_nonneg (d z))).mpr hosc
  nlinarith only [hvar, hsq, sq_nonneg (f x + f y)]

/-- A universal resistance inequality for real scalar periodic functions.
The conductivity is any continuous positive function of the axial coordinate. -/
theorem general_resistance_real (a f d : Circle1 → ℝ) (ha : Continuous a) (hpos : ∀t, 0 < a t)
    (hf : Continuous f) (hd : Continuous d) (hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f s) (d t) t)
    (hm : (∫ t, f t ∂μ₁) = 0) :
    16 * (∫ t, (f t)^2 ∂μ₁) ≤ resistance a * ∫ t, a t * (d t)^2 ∂μ₁ := by
  have h := weighted_coefficient_bound a (fun t => ((|d t| : ℝ) : ℂ)) ha hpos
    (Complex.continuous_ofReal.comp hd.abs) 0
  have h₀ : fourierCoeff (fun t => ((|d t| : ℝ) : ℂ)) 0 = ((∫ t, |d t| ∂μ₁ : ℝ) : ℂ) := by
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, integral_complex_ofReal]
  rw [h₀, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun t => abs_nonneg (d t))] at h
  refine (variation_mean_zero f d hf hd hder hm).trans ?_
  simpa only [energy, Complex.norm_real, Real.norm_eq_abs, abs_abs, sq_abs] using h

/-- Complex mean-zero functions satisfy the same resistance estimate by
applying the real inequality to their two components. -/
theorem general_resistance_complex (a : Circle1 → ℝ) (f d : Circle1 → ℂ)
    (ha : Continuous a) (hpos : ∀t, 0 < a t) (hf : Continuous f) (hd : Continuous d)
    (hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f s) (d t) t) (hm : (∫ t, f t ∂μ₁) = 0) :
    16 * (∫ t, ‖f t‖^2 ∂μ₁) ≤ resistance a * energy a d := by
  have hi := hf.integrable_of_hasCompactSupport (μ := μ₁) (HasCompactSupport.of_compactSpace _)
  have hr := general_resistance_real a (fun t => (f t).re) (fun t => (d t).re) ha hpos
    (Complex.continuous_re.comp hf) (Complex.continuous_re.comp hd)
    (fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hder t))
    (by exact (integral_re hi).trans (congrArg Complex.re hm))
  have hj := general_resistance_real a (fun t => (f t).im) (fun t => (d t).im) ha hpos
    (Complex.continuous_im.comp hf) (Complex.continuous_im.comp hd)
    (fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hder t))
    (by exact (integral_im hi).trans (congrArg Complex.im hm))
  have hs (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hI (g : Circle1 → ℝ) (h : Continuous g) : Integrable g μ₁ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [energy, hs, mul_add]
  rw [integral_add (hI (fun t => (f t).re^2) ((Complex.continuous_re.comp hf).pow 2)) (hI (fun t => (f t).im^2) ((Complex.continuous_im.comp hf).pow 2)),
    integral_add (hI (fun t => a t * (d t).re^2) (ha.mul ((Complex.continuous_re.comp hd).pow 2)))
      (hI (fun t => a t * (d t).im^2) (ha.mul ((Complex.continuous_im.comp hd).pow 2))),
    mul_add, mul_add]
  exact add_le_add hr hj

section Fibre

open UnitAddTorus

attribute [local instance] circleHaarMeasureSpace

/-- The uniform axial resistance estimate for weak periodic fibres. The
axial weight may vary arbitrarily with all three coordinates. -/
theorem general_weak_fibre (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x) (R : ℝ)
    (hR : ∀ x, resistance (fun t => a (orbit x t)) ≤ R)
    (k : Phase) (hk : k 0 = 0) (u : FormVector k)
    (h0 : ∀ n : Index, n 0 = 0 → mFourierCoeff u.val n = 0) :
    16 * ‖u.val‖^2 ≤ R * ∫ x, a x * ‖u.grad 0 x‖^2 := by
  apply weak_fibre_of_polynomial a ha hpos R _ k hk u h0
  intro S c hc
  let f := scalarFourierValue S c
  let d := scalarFourierValue S (scalarDCoeff c 0)
  have hf : Continuous f := scalarFourierValue_continuous S c
  have hd : Continuous d := scalarFourierValue_continuous S (scalarDCoeff c 0)
  apply integrate_orbit_bound (fun x => ‖f x‖^2) (fun x => a x * ‖d x‖^2)
    (hf.norm.pow 2) (ha.mul (hd.norm.pow 2)) 16 R
  intro x
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => f (orbit x s)) (Complex.I * d (orbit x t)) t := by
    apply (HasDerivAt.fun_sum (u := S) (fun n _ => (wave_translation_deriv n 0 x t).const_mul (c n))).congr_deriv
    dsimp [d, scalarFourierValue, scalarDCoeff, orbit, coordinateShift]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hm : (∫ t, f (orbit x t) ∂μ₁) = 0 := by
    rw [← show fourierCoeff (fun t => f (orbit x t)) 0 = ∫ t, f (orbit x t) ∂μ₁ by
      simp only [fourierCoeff, neg_zero, fourier_zero, one_smul]]
    rw [show fourierCoeff (fun t => f (orbit x t)) 0 = _ from coeff_orbit S c x 0]
    apply Finset.sum_eq_zero
    intro n hn
    by_cases h : n 0 = 0
    · simp [hc n hn h]
    · simp only [Pi.single_eq_of_ne (Ne.symm h), mul_zero]
  have h := general_resistance_complex (fun t => a (orbit x t)) (fun t => f (orbit x t))
    (fun t => Complex.I * d (orbit x t)) (ha.comp (orbit_continuous_right x))
    (fun t => hpos _) (hf.comp (orbit_continuous_right x))
    (continuous_const.mul (hd.comp (orbit_continuous_right x))) hder hm
  simp only [energy, norm_mul, Complex.norm_I, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hR x) (integral_nonneg fun t => mul_nonneg (hpos _).le (sq_nonneg _)))

end Fibre

end PeriodicAcoustic.AxialResistance
