import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ZetaValues

/-! Weighted axial Poincaré bounds from the resistance and the two Fourier
parities of a half-periodic material. -/

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators

namespace PeriodicAcoustic.AxialResistance

/-- Inverse square of an axial label. Lean's zero inverse omits the mean. -/
private def invSq (n : ℤ) : ℝ := 1 / (n : ℝ)^2

private def evenInvSq (n : ℤ) : ℝ := if 2 ∣ n then invSq n else 0

private theorem hasSum_invSq : HasSum invSq (Real.pi^2/3) := by
  have hp : HasSum (fun n : ℕ => invSq n) (Real.pi^2/6) := hasSum_zeta_two
  have hm : HasSum (fun n : ℕ => invSq (-n)) (Real.pi^2/6) := by simpa [invSq] using hp
  have h : HasSum invSq (Real.pi^2/6 + Real.pi^2/6 - invSq 0) := hp.of_nat_of_neg hm
  rwa [show Real.pi^2/6 + Real.pi^2/6 - invSq 0 = Real.pi^2/3 by norm_num [invSq]; ring] at h

/-- The even nonzero axial labels contribute exactly π²/12. -/
theorem hasSum_even_invSq : HasSum (fun n : ℤ => if 2 ∣ n then 1/(n : ℝ)^2 else 0)
    (Real.pi^2/12) := by
  change HasSum evenInvSq _
  have hi : Function.Injective (fun n : ℤ => 2*n) := fun _ _ h => mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) h
  apply (hi.hasSum_iff (fun n hn => ?_)).mp
  · have hm (n : ℤ) : (evenInvSq ∘ fun x : ℤ => 2*x) n = (1/4 : ℝ) * invSq n := by
      simp only [Function.comp_apply, evenInvSq, dvd_mul_right, ite_true, invSq, Int.cast_mul,
        Int.cast_ofNat, mul_pow, one_div, mul_inv_rev]
      ring
    rw [funext hm, show Real.pi^2/12 = (1/4:ℝ) * (Real.pi^2/3) by ring]
    exact hasSum_invSq.mul_left _
  · apply ite_eq_right
    exact fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩

/-- The odd axial labels contribute exactly π²/4. -/
theorem hasSum_odd_invSq : HasSum (fun n : ℤ => if 2 ∣ n then 0 else 1/(n : ℝ)^2)
    (Real.pi^2/4) := by
  have h (n : ℤ) : (if 2 ∣ n then 0 else 1/(n : ℝ)^2) =
      invSq n - (if 2 ∣ n then 1/(n : ℝ)^2 else 0) := by by_cases hn : 2 ∣ n <;> simp [invSq, hn]
  rw [funext h, show Real.pi^2/4 = Real.pi^2/3 - Real.pi^2/12 by ring]
  exact hasSum_invSq.sub hasSum_even_invSq

/-- If every derivative coefficient in one parity sector has squared size
at most R, summing the inverse squared momenta bounds its entire value mass. -/
theorem parity_mass_bound (even : Bool) (c : ℤ → ℂ) (R : ℝ)
    (hz : c 0 = 0) (hs : Summable (fun n => ‖c n‖^2))
    (hd : ∀ n : ℤ, decide (2 ∣ n) = even → (2*Real.pi*n)^2 * ‖c n‖^2 ≤ R) :
    (∑' n : ℤ, (if decide (2 ∣ n) = even then ‖c n‖^2 else 0)) ≤ R / (if even then 48 else 16) := by
  classical
  let mass (n : ℤ) := if decide (2 ∣ n) = even then ‖c n‖^2 else 0
  let p (n : ℤ) := if decide (2 ∣ n) = even then invSq n else 0
  have hm : Summable mass := hs.of_nonneg_of_le (fun n => by dsimp [mass]; split <;> positivity)
    (fun n => by dsimp [mass]; split <;> simp)
  have hp : HasSum p (if even then Real.pi^2/12 else Real.pi^2/4) := by
    cases even with
    | false =>
      have h (n : ℤ) : p n = (if 2 ∣ n then 0 else 1/(n : ℝ)^2) := by
        by_cases he : 2 ∣ n <;> simp [p, invSq, he]
      rw [funext h]
      exact hasSum_odd_invSq
    | true =>
      have h (n : ℤ) : p n = (if 2 ∣ n then 1/(n : ℝ)^2 else 0) := by
        by_cases he : 2 ∣ n <;> simp [p, invSq, he]
      rw [funext h]
      exact hasSum_even_invSq
  have hπ : 0 < (2 * Real.pi)^2 := by positivity
  have hle (n : ℤ) : mass n ≤ (R/(2*Real.pi)^2)*p n := by
    by_cases ht : decide (2 ∣ n) = even
    · simp only [mass, p, ht, ite_true, invSq]
      by_cases hn : n = 0
      · subst n; simp [hz]
      · have hn' : 0 < (n : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
        have h := hd n ht
        rw [mul_pow] at h
        rw [one_div, ← div_eq_mul_inv, le_div_iff₀ hn', le_div_iff₀ hπ]
        linarith only [h]
    · simp [mass, p, ht]
  have h := hm.tsum_le_tsum hle ((hp.mul_left (R / (2*Real.pi)^2)).summable)
  rw [(hp.mul_left (R / (2*Real.pi)^2)).tsum_eq] at h
  refine h.trans_eq ?_
  cases even <;> simp <;> field_simp [Real.pi_ne_zero] <;> ring

abbrev Circle1 := AddCircle (1 : ℝ)
local notation "μ₁" => (AddCircle.haarAddCircle : Measure Circle1)

def resistance (a : Circle1 → ℝ) : ℝ := ∫ t, (a t)⁻¹ ∂μ₁
def energy (a : Circle1 → ℝ) (d : Circle1 → ℂ) : ℝ := ∫ t, a t * ‖d t‖^2 ∂μ₁

/-- A Fourier coefficient of an axial derivative is bounded in terms of
the weighted energy and the integral of the reciprocal conductivity. -/
theorem weighted_coefficient_bound_memLp (a : Circle1 → ℝ) (d : Circle1 → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hd : MemLp d 2 μ₁) (n : ℤ) :
    ‖fourierCoeff d n‖^2 ≤ resistance a * energy a d := by
  let F (t : Circle1) := (Real.sqrt (a t))⁻¹
  let G (t : Circle1) := Real.sqrt (a t) * ‖d t‖
  have hF : Continuous F := (Real.continuous_sqrt.comp ha).inv₀ fun t => (Real.sqrt_pos.mpr (hpos t)).ne'
  have hG : MemLp G 2 μ₁ := hd.norm.mul'
    ((Real.continuous_sqrt.comp ha).memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) μ₁)
  have hfg := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ₁) Real.HolderConjugate.two_two
    (f := F) (g := G) (Eventually.of_forall fun t => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Eventually.of_forall fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by simpa using hG)
  have hprod (t : Circle1) : F t * G t = ‖d t‖ := by
    dsimp only [F,G]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos t)).ne', one_mul]
  have hFs (t : Circle1) : F t ^ (2 : ℝ) = (a t)⁻¹ := by
    dsimp only [F]
    rw [Real.rpow_two, inv_pow, Real.sq_sqrt (hpos t).le]
  have hGs (t : Circle1) : G t ^ (2 : ℝ) = a t * ‖d t‖^2 := by
    dsimp only [G]
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hpos t).le]
  simp only [hprod, hFs, hGs, ← Real.sqrt_eq_rpow] at hfg
  have hnorm : ‖fourierCoeff d n‖ ≤ ∫ t, ‖d t‖ ∂μ₁ := by
    simpa only [fourierCoeff, norm_smul, fourier_apply, Circle.norm_coe, one_mul] using
      (norm_integral_le_integral_norm (μ := μ₁) (fun t : Circle1 => fourier (-n) t • d t))
  have hres : 0 ≤ resistance a := integral_nonneg fun t => inv_nonneg.mpr (hpos t).le
  have hen : 0 ≤ energy a d := integral_nonneg fun t => mul_nonneg (hpos t).le (sq_nonneg _)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
    (hnorm.trans hfg)
  change _ ≤ (Real.sqrt (resistance a) * Real.sqrt (energy a d))^2 at hsq
  simpa only [mul_pow, Real.sq_sqrt hres, Real.sq_sqrt hen] using hsq

theorem weighted_coefficient_bound (a : Circle1 → ℝ) (d : Circle1 → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hd : Continuous d) (n : ℤ) :
    ‖fourierCoeff d n‖^2 ≤ resistance a * energy a d :=
  weighted_coefficient_bound_memLp a d ha hpos
    (hd.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) n

def half : Circle1 := ((1/2 : ℝ) : Circle1)

private theorem fourier_at_half (n : ℤ) (t : Circle1) :
    fourier n (t + half) = fourier n t * (if 2 ∣ n then 1 else -1) := by
  have hhalf : (AddCircle.toCircle half : ℂ) = -1 := by
    have h := fourier_add_half_inv_index (T := (1 : ℝ)) (n := 1) one_ne_zero zero_lt_one (0 : Circle1)
    simpa only [Int.cast_one, div_one, zero_add, fourier_eval_zero, fourier_one, half] using h
  rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  congr 1
  rw [AddCircle.toCircle_zsmul, Circle.coe_zpow, hhalf, neg_one_zpow_eq_ite]
  simp only [even_iff_two_dvd]

private theorem coeff_translate (d : Circle1 → ℂ) (n : ℤ) :
    fourierCoeff (fun t => d (t+half)) n = (if 2 ∣ n then 1 else -1) * fourierCoeff d n := by
  have h := integral_add_right_eq_self (μ := μ₁) (fun t : Circle1 => fourier (-n) t * d t) half
  simp only [fourier_at_half, dvd_neg] at h
  by_cases hn : 2 ∣ n
  · simpa only [fourierCoeff, smul_eq_mul, hn, ite_true, one_mul, mul_one] using h
  · simp only [hn, ite_false, mul_neg_one, neg_mul, integral_neg] at h
    simpa only [fourierCoeff, smul_eq_mul, hn, ite_false, neg_one_mul, neg_neg] using congrArg Neg.neg h

private def part (even : Bool) (d : Circle1 → ℂ) (t : Circle1) : ℂ :=
  (1/2 : ℂ) * (d t + (if even then 1 else -1) * d (t+half))

private theorem part_memLp (b : Bool) {d : Circle1 → ℂ} (hd : MemLp d 2 μ₁) :
    MemLp (part b d) 2 μ₁ := by
  have htr : MemLp (fun t => d (t+half)) 2 μ₁ := hd.comp_measurePreserving (measurePreserving_add_right μ₁ half)
  exact (hd.add (htr.const_mul (if b then 1 else -1))).const_mul (1/2 : ℂ)

private theorem coeff_part (d : Circle1 → ℂ) (hd : MemLp d 2 μ₁) (n : ℤ) (b : Bool)
    (hn : decide (2 ∣ n) = b) : fourierCoeff (part b d) n = fourierCoeff d n := by
  let s : ℂ := if b then 1 else -1
  let g := fun t : Circle1 => s * d (t+half)
  have hdi : Integrable d μ₁ := hd.integrable (by norm_num)
  have hg : Integrable g μ₁ :=
    ((measurePreserving_add_right μ₁ half).integrable_comp_of_integrable hdi).const_mul s
  change fourierCoeff (fun t => (1/2 : ℂ) * (d + g) t) n = _
  rw [fourierCoeff.const_mul, fourierCoeff.add hdi hg, Pi.add_apply]
  change _ * (fourierCoeff d n + fourierCoeff (fun t => s * d (t+half)) n) = _
  rw [fourierCoeff.const_mul, coeff_translate]
  subst b
  by_cases he : 2 ∣ n <;> simp [s, he] <;> ring

private theorem weighted_sq_integrable (a : Circle1 → ℝ) (ha : Continuous a)
    (g : Circle1 → ℂ) (hg : MemLp g 2 μ₁) : Integrable (fun t => a t * ‖g t‖^2) μ₁ := by
  have hi : Integrable (fun t => ‖g t‖^2) μ₁ := hg.integrable_norm_pow (by decide : 2 ≠ 0)
  let f : C(Circle1, ℝ) := ⟨a, ha⟩
  exact hi.bdd_mul ha.aestronglyMeasurable (Eventually.of_forall fun t => f.norm_coe_le_norm t)

private theorem translated_average (f : Circle1 → ℝ) (hf : Integrable f μ₁) :
    (∫ t, (1/2 : ℝ) * (f t + f (t+half)) ∂μ₁) = ∫ t, f t ∂μ₁ := by
  have hs : Integrable (fun t : Circle1 => f (t+half)) μ₁ :=
    (measurePreserving_add_right μ₁ half).integrable_comp_of_integrable hf
  rw [integral_const_mul, integral_add hf hs, integral_add_right_eq_self]
  ring

private theorem energy_split (a : Circle1 → ℝ) (d : Circle1 → ℂ) (ha : Continuous a)
    (hd : MemLp d 2 μ₁) (hp : ∀ t, a (t + half) = a t) :
    energy a (part true d) + energy a (part false d) = energy a d := by
  let f := fun t : Circle1 => a t * ‖d t‖^2
  have hf : Integrable f μ₁ := weighted_sq_integrable a ha d hd
  have hpar (t : Circle1) : a t * ‖part true d t‖^2 + a t * ‖part false d t‖^2 =
      (1/2 : ℝ) * (f t + f (t+half)) := by
    change a t * ‖(1/2 : ℂ) * (d t + 1 * d (t+half))‖^2 +
      a t * ‖(1/2 : ℂ) * (d t + (-1) * d (t+half))‖^2 = _
    dsimp only [f]
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg, hp, norm_mul, norm_mul]
    have h := congrArg (fun y : ℝ => a t*y) (parallelogram_law_with_norm ℂ (d t) (d (t+half)))
    norm_num [mul_pow]
    linarith only [h]
  have h1 := weighted_sq_integrable a ha (part true d) (part_memLp true hd)
  have h2 := weighted_sq_integrable a ha (part false d) (part_memLp false hd)
  exact (integral_add h1 h2).symm.trans <|
    (integral_congr_ae (Eventually.of_forall hpar)).trans (translated_average f hf)

/-- Weighted Poincaré inequality on the unit circle for a half-periodic weight.
The Fourier derivative hypothesis applies equally to the ordinary derivative
and to the momentum derivative −i∂, since only squared moduli occur. -/
theorem resistance_mean_zero_of_memLp (a : Circle1 → ℝ) (d : Circle1 → ℂ) (v : Lp ℂ 2 μ₁)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hd : MemLp d 2 μ₁)
    (hp : ∀ t, a (t+half) = a t) (hz : fourierCoeff v 0 = 0)
    (hder : ∀ n : ℤ, ‖fourierCoeff d n‖^2 = (2*Real.pi*n)^2 * ‖fourierCoeff v n‖^2) :
    16 * (∫ t, ‖v t‖^2 ∂μ₁) ≤ resistance a * energy a d := by
  let m (b : Bool) (n : ℤ) := if decide (2 ∣ n) = b then ‖fourierCoeff v n‖ ^ 2 else 0
  have hm := hasSum_sq_fourierCoeff v
  have hs (b : Bool) : Summable (m b) := hm.summable.of_nonneg_of_le
    (fun n => by dsimp [m]; split <;> positivity) (fun n => by dsimp [m]; split <;> simp)
  have htotal : (∑' n, m true n) + ∑' n, m false n = ∫ t, ‖v t‖^2 ∂μ₁ := by
    rw [← (hs true).tsum_add (hs false), ← hm.tsum_eq]
    apply tsum_congr
    intro n
    by_cases he : 2 ∣ n <;> simp [m, he]
  have hr : 0 ≤ resistance a := integral_nonneg fun t => inv_nonneg.mpr (hpos t).le
  have he (b : Bool) : 0 ≤ energy a (part b d) := integral_nonneg fun t => mul_nonneg (hpos t).le (sq_nonneg _)
  have h (b : Bool) : (∑' n, m b n) ≤ resistance a * energy a (part b d) / (if b then 48 else 16) := by
    refine parity_mass_bound b _ _ hz hm.summable (fun n hn => ?_)
    rw [← hder, ← coeff_part d hd n b hn]
    exact weighted_coefficient_bound_memLp a _ ha hpos (part_memLp b hd) n
  have h1 := h true
  have h2 := h false
  simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
  rw [← htotal, ← energy_split a d ha hd hp, mul_add]
  linarith only [h1, h2, mul_nonneg hr (he true)]

theorem resistance_mean_zero (a : Circle1 → ℝ) (d : Circle1 → ℂ) (v : Lp ℂ 2 μ₁)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hd : Continuous d)
    (hp : ∀ t, a (t+half) = a t) (hz : fourierCoeff v 0 = 0)
    (hder : ∀ n : ℤ, ‖fourierCoeff d n‖^2 = (2*Real.pi*n)^2 * ‖fourierCoeff v n‖^2) :
    16 * (∫ t, ‖v t‖^2 ∂μ₁) ≤ resistance a * energy a d :=
  resistance_mean_zero_of_memLp a d v ha hpos
    (hd.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hp hz hder

end PeriodicAcoustic.AxialResistance
