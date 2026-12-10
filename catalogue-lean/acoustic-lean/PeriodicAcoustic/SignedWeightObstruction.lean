import PeriodicAcoustic.InclinedRealTangent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The strict constant-weight obstruction for the literal signed example. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Topology

namespace PeriodicAcoustic.SignedWeightObstruction

def sinProfile : C(ℝ, ℝ) := ⟨Real.sin, Real.continuous_sin⟩

def m₁ : C(ℝ, ℝ) := (11 / 2 : ℝ) • 1 + (9 / 2 : ℝ) • sinProfile

def m₂ : C(ℝ, ℝ) := (11 / 2 : ℝ) • 1 - (9 / 2 : ℝ) • sinProfile

theorem literal_diagonal_bounds (θ : ℝ) : 1 ≤ m₁ θ ∧ 1 ≤ m₂ θ := by
  simp only [m₁, m₂, sinProfile, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.coe_mk, smul_eq_mul, mul_one]
  constructor <;> linarith [Real.neg_one_le_sin θ, Real.sin_le_one θ]

/-- The literal example has a strictly positive Schur determinant everywhere. -/
theorem literal_schur_determinant (θ : ℝ) : 6 ≤ m₁ θ * m₂ θ - 2 ^ 2 := by
  simp only [m₁, m₂, sinProfile, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.coe_mk, smul_eq_mul, mul_one]
  have h := sq_le_sq₀ (abs_nonneg (Real.sin θ)) zero_le_one |>.mpr (Real.abs_sin_le_one θ)
  rw [sq_abs] at h
  nlinarith

/-- For negative sign product, the two exact slices force opposite ratios. -/
theorem no_strict_constant_weights (w₁ w₂ : ℝ) (_h₁ : 0 < w₁) (h₂ : 0 < w₂) :
    ¬ (∀ θ, 2 * w₂ < w₁ * m₁ θ ∧ 2 * w₁ < w₂ * m₂ θ) := by
  intro h
  have ha := (h (-(Real.pi / 2))).1
  have hb := (h (Real.pi / 2)).2
  simp [m₁, sinProfile, smul_eq_mul, Real.sin_neg, Real.sin_pi_div_two] at ha
  simp [m₂, sinProfile, smul_eq_mul, Real.sin_pi_div_two] at hb
  linarith

/-- At the two extreme slices the lower ratio bound is `2` and the upper
ratio bound is `1/2`, respectively. -/
theorem literal_slice_ratio_bounds (w₁ w₂ : ℝ) (h₂ : 0 < w₂) :
    (2 * w₂ < w₁ * m₁ (-(Real.pi / 2)) ↔ 2 < w₁ / w₂) ∧
      (2 * w₁ < w₂ * m₂ (Real.pi / 2) ↔ w₁ / w₂ < 1 / 2) := by
  constructor
  · rw [lt_div_iff₀ h₂]
    have h : m₁ (-(Real.pi / 2)) = 1 := by
      norm_num [m₁, sinProfile, smul_eq_mul, Real.sin_neg, Real.sin_pi_div_two]
    rw [h, mul_one]
  · rw [div_lt_iff₀ h₂]
    have h : m₂ (Real.pi / 2) = 1 := by
      norm_num [m₂, sinProfile, smul_eq_mul, Real.sin_pi_div_two]
    rw [h, mul_one]
    constructor <;> intro hh <;> linarith

def angleMean : C(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∫ θ in -Real.pi..Real.pi, f θ) / (2 * Real.pi)
  map_add' f g := by
    change (∫ θ in -Real.pi..Real.pi, f θ + g θ) / _ = _
    rw [intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _) (g.continuous.intervalIntegrable _ _)]
    exact add_div _ _ _
  map_smul' s f := by
    change (∫ θ in -Real.pi..Real.pi, s * f θ) / _ = _
    rw [intervalIntegral.integral_const_mul]
    simp [mul_div_assoc]

private theorem angleMean_one : angleMean 1 = 1 := by
  change ((∫ θ : ℝ in -Real.pi..Real.pi, 1) / (2 * Real.pi)) = 1
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  field_simp [Real.pi_ne_zero]
  ring

private theorem angleMean_sin_odd (n : ℕ) (hn : Odd n) : angleMean (sinProfile ^ n) = 0 := by
  let f := fun θ : ℝ => Real.sin θ ^ n
  have hf (θ : ℝ) : f (-θ) = -f θ := by simp [f, Real.sin_neg, hn.neg_pow]
  have h := intervalIntegral.integral_comp_neg (f := f) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg, hf, intervalIntegral.integral_neg] at h
  change (∫ θ in -Real.pi..Real.pi, f θ) / (2 * Real.pi) = 0
  rw [show (∫ θ in -Real.pi..Real.pi, f θ) = 0 by linarith, zero_div]

private theorem angleMean_sin_two : angleMean (sinProfile ^ 2) = 1 / 2 := by
  change (∫ θ in -Real.pi..Real.pi, Real.sin θ ^ 2) / (2 * Real.pi) = 1 / 2
  rw [integral_sin_sq, Real.sin_neg, Real.sin_pi]
  field_simp [Real.pi_ne_zero]
  ring

private theorem angleMean_sin_four : angleMean (sinProfile ^ 4) = 3 / 8 := by
  change (∫ θ in -Real.pi..Real.pi, Real.sin θ ^ (2 + 2 : ℕ)) / (2 * Real.pi) = 3 / 8
  rw [integral_sin_pow, integral_sin_sq, Real.sin_neg, Real.sin_pi]
  field_simp [Real.pi_ne_zero]
  ring

def packetMass (q : ℝ) : C(ℝ, ℝ) := (1 + q • sinProfile) ^ 4

private theorem angleMean_packetMass (q : ℝ) :
    angleMean (packetMass q) = 1 + 3 * q ^ 2 + (3 / 8) * q ^ 4 := by
  have h : packetMass q = 1 + (4 * q) • sinProfile + (6 * q ^ 2) • sinProfile ^ 2 +
      (4 * q ^ 3) • sinProfile ^ 3 + q ^ 4 • sinProfile ^ 4 := by
    ext θ
    change (1 + q * Real.sin θ) ^ 4 = _
    simp [sinProfile, smul_eq_mul]
    ring
  have hsin : angleMean sinProfile = 0 := by simpa using angleMean_sin_odd 1 (by decide)
  rw [h]
  simp only [map_add, map_smul, smul_eq_mul, angleMean_one, hsin,
    angleMean_sin_odd 3 (by decide), angleMean_sin_two, angleMean_sin_four]
  ring

private theorem angleMean_sin_packetMass (q : ℝ) :
    angleMean (sinProfile * packetMass q) = 2 * q + (3 / 2) * q ^ 3 := by
  have h : sinProfile * packetMass q = sinProfile + (4 * q) • sinProfile ^ 2 +
      (6 * q ^ 2) • sinProfile ^ 3 + (4 * q ^ 3) • sinProfile ^ 4 + q ^ 4 • sinProfile ^ 5 := by
    ext θ
    change Real.sin θ * (1 + q * Real.sin θ) ^ 4 = _
    simp [sinProfile, smul_eq_mul]
    ring
  have hsin : angleMean sinProfile = 0 := by simpa using angleMean_sin_odd 1 (by decide)
  rw [h]
  simp only [map_add, map_smul, smul_eq_mul, hsin,
    angleMean_sin_odd 3 (by decide), angleMean_sin_odd 5 (by decide), angleMean_sin_two, angleMean_sin_four]
  ring

def activeWave (n : ℤ) (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t)

private theorem activeWave_norm (n : ℤ) (t : ℝ) : ‖activeWave n t‖ = 1 := by
  unfold activeWave
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem activeWave_periodic (n : ℤ) : Function.Periodic (activeWave n) 1 := by
  intro t
  unfold activeWave
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem activeWave_hasDerivAt (n : ℤ) (t : ℝ) :
    HasDerivAt (activeWave n) (2 * Real.pi * Complex.I * (n : ℂ) * activeWave n t) t := by
  have h := ((hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi * Complex.I * (n : ℂ))).cexp
  change HasDerivAt (activeWave n) (activeWave n t * (2 * Real.pi * Complex.I * (n : ℂ) * 1)) t at h
  simpa only [mul_one, mul_comm (activeWave n t)] using h

private theorem activeWave_momentum (n : ℤ) (t : ℝ) :
    -Complex.I * deriv (activeWave n) t = (2 * Real.pi * (n : ℝ) : ℝ) • activeWave n t := by
  rw [(activeWave_hasDerivAt n t).deriv, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  push_cast
  linear_combination (- (2 * ↑Real.pi * (n : ℂ) * activeWave n t)) * Complex.I_sq

def literalTrial (n₁ n₂ : ℤ) (q : ℝ) (t₁ t₂ θ : ℝ) : ℂ :=
  activeWave n₁ t₁ * activeWave n₂ t₂ * (((1 + q * Real.sin θ) ^ 2 : ℝ) : ℂ)

/-- These tests are genuine periodic trial functions in all three marked variables. -/
theorem literalTrial_marked_periods (n₁ n₂ : ℤ) (q t₁ t₂ θ : ℝ) :
    literalTrial n₁ n₂ q (t₁ + 1) t₂ θ = literalTrial n₁ n₂ q t₁ t₂ θ ∧
    literalTrial n₁ n₂ q t₁ (t₂ + 1) θ = literalTrial n₁ n₂ q t₁ t₂ θ ∧
    literalTrial n₁ n₂ q t₁ t₂ (θ + 2 * Real.pi) = literalTrial n₁ n₂ q t₁ t₂ θ := by
  simp [literalTrial, activeWave_periodic n₁ t₁, activeWave_periodic n₂ t₂, Real.sin_add_two_pi]

def momentum₁ (u : ℝ → ℝ → ℝ → ℂ) (t₁ t₂ θ : ℝ) : ℂ :=
  -Complex.I * deriv (fun t => u t t₂ θ) t₁

def momentum₂ (u : ℝ → ℝ → ℝ → ℂ) (t₁ t₂ θ : ℝ) : ℂ :=
  -Complex.I * deriv (fun t => u t₁ t θ) t₂

private theorem literalTrial_momentum₁ (n₁ n₂ : ℤ) (q t₁ t₂ θ : ℝ) :
    momentum₁ (literalTrial n₁ n₂ q) t₁ t₂ θ = (2 * Real.pi * (n₁ : ℝ) : ℝ) • literalTrial n₁ n₂ q t₁ t₂ θ := by
  have h := activeWave_hasDerivAt n₁ t₁
  unfold momentum₁ literalTrial
  rw [((h.mul_const _).mul_const _).deriv, ← mul_assoc, ← mul_assoc, ← h.deriv, activeWave_momentum]
  simp only [smul_mul_assoc]

private theorem literalTrial_momentum₂ (n₁ n₂ : ℤ) (q t₁ t₂ θ : ℝ) :
    momentum₂ (literalTrial n₁ n₂ q) t₁ t₂ θ = (2 * Real.pi * (n₂ : ℝ) : ℝ) • literalTrial n₁ n₂ q t₁ t₂ θ := by
  have h := activeWave_hasDerivAt n₂ t₂
  unfold momentum₂ literalTrial
  rw [((h.const_mul _).mul_const _).deriv]
  let a : ℂ := ((1 + q * Real.sin θ) ^ 2 : ℝ)
  have he : -Complex.I * (activeWave n₁ t₁ * deriv (activeWave n₂) t₂ * a) =
      activeWave n₁ t₁ * (-Complex.I * deriv (activeWave n₂) t₂) * a := by ring
  rw [← h.deriv, he, activeWave_momentum]
  simp only [mul_smul_comm, smul_mul_assoc]
  rfl

/-- The signed derivative in the sector with first active momentum positive
and second active momentum negative. The mixed entry is the literal `2`. -/
def signedDensity (w₁ w₂ : ℝ) (u : ℝ → ℝ → ℝ → ℂ) (t₁ t₂ θ : ℝ) : ℝ :=
  (conj (u t₁ t₂ θ) * ((2 * w₁ * m₁ θ - 4 * w₂ : ℝ) • momentum₁ u t₁ t₂ θ +
    (4 * w₁ - 2 * w₂ * m₂ θ : ℝ) • momentum₂ u t₁ t₂ θ)).re

def literalModeDensity (w₁ w₂ : ℝ) (n₁ n₂ : ℤ) (q : ℝ) : C(ℝ, ℝ) :=
  (4 * Real.pi) • (((n₁ : ℝ) • (w₁ • m₁ - (2 * w₂) • 1) +
    (-(n₂ : ℝ)) • (w₂ • m₂ - (2 * w₁) • 1)) * packetMass q)

theorem literal_signed_density (w₁ w₂ : ℝ) (n₁ n₂ : ℤ) (q t₁ t₂ θ : ℝ) :
    signedDensity w₁ w₂ (literalTrial n₁ n₂ q) t₁ t₂ θ = literalModeDensity w₁ w₂ n₁ n₂ q θ := by
  unfold signedDensity
  rw [literalTrial_momentum₁, literalTrial_momentum₂]
  let u := literalTrial n₁ n₂ q t₁ t₂ θ
  have hu : ‖u‖ ^ 2 = (1 + q * Real.sin θ) ^ 4 := by
    simp only [u, literalTrial, norm_mul, activeWave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    ring
  rw [smul_smul, smul_smul, ← add_smul]
  change (conj u * (_ • u)).re = _
  rw [mul_smul_comm, Complex.conj_mul', Complex.real_smul, Complex.re_ofReal_mul,
    ← Complex.ofReal_pow, Complex.ofReal_re, hu]
  simp [literalModeDensity, packetMass, sinProfile, smul_eq_mul, m₁, m₂]
  ring

private theorem angleMean_literal_mode (w₁ w₂ : ℝ) (n₁ n₂ : ℤ) (q : ℝ) :
    angleMean (literalModeDensity w₁ w₂ n₁ n₂ q) =
      let W := angleMean (packetMass q)
      let S := angleMean (sinProfile * packetMass q)
      (4 * Real.pi) * ((n₁ : ℝ) * (w₁ * ((11 / 2) * W + (9 / 2) * S) - 2 * w₂ * W) +
        (-(n₂ : ℝ)) * (w₂ * ((11 / 2) * W - (9 / 2) * S) - 2 * w₁ * W)) := by
  simp only [literalModeDensity, add_mul, sub_mul, smul_mul_assoc, map_add, map_sub,
    map_smul, smul_eq_mul, one_mul, m₁, m₂]

private theorem affine_neg_of_large_pos_nat {A : ℝ} (hA : A < 0) (B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * A + B < 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (B / -A))
  have h₀ : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hB := (div_lt_iff₀ (neg_pos.mpr hA)).mp ((le_max_right _ _).trans_lt hn)
  exact ⟨n, by exact_mod_cast h₀, by linarith⟩

/-- In one of the two explicit passive packets, a high active mode makes the
actual signed full-space form strictly negative for each positive weight pair. -/
theorem literal_signed_form_has_negative_mode (w₁ w₂ : ℝ) (h₁ : 0 < w₁) (_h₂ : 0 < w₂) :
    ∃ n₁ n₂ : ℤ, 0 < n₁ ∧ n₂ < 0 ∧ ∃ q : ℝ, (q = -1 ∨ q = 1) ∧
      ∀ t₁ t₂ : ℝ,
        (∫ θ in -Real.pi..Real.pi, signedDensity w₁ w₂ (literalTrial n₁ n₂ q) t₁ t₂ θ) < 0 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h₀ : 0 < 4 * Real.pi := by positivity
  have hm (n₁ n₂ : ℤ) (q : ℝ) (t₁ t₂ : ℝ) (hmean : angleMean (literalModeDensity w₁ w₂ n₁ n₂ q) < 0) :
      (∫ θ in -Real.pi..Real.pi, signedDensity w₁ w₂ (literalTrial n₁ n₂ q) t₁ t₂ θ) < 0 := by
    simp_rw [literal_signed_density]
    simpa only [zero_mul] using (div_lt_iff₀ hπ).mp hmean
  by_cases hs : w₁ ≤ w₂
  · have hA : (133 / 16 : ℝ) * w₁ - (35 / 4) * w₂ < 0 := by linarith only [hs, h₁, _h₂]
    obtain ⟨n, hn, hneg⟩ := affine_neg_of_large_pos_nat hA ((637 / 16 : ℝ) * w₂ - (35 / 4) * w₁)
    refine ⟨n, -1, by exact_mod_cast hn, by decide, -1, Or.inl rfl, fun t₁ t₂ => hm _ _ _ t₁ t₂ ?_⟩
    rw [angleMean_literal_mode, angleMean_packetMass, angleMean_sin_packetMass]
    apply mul_neg_of_pos_of_neg h₀
    push_cast
    norm_num
    linarith
  · have hA : (133 / 16 : ℝ) * w₂ - (35 / 4) * w₁ < 0 := by linarith only [hs, h₁, _h₂]
    obtain ⟨n, hn, hneg⟩ := affine_neg_of_large_pos_nat hA ((637 / 16 : ℝ) * w₁ - (35 / 4) * w₂)
    refine ⟨1, -(n : ℤ), by decide, by exact_mod_cast neg_neg_of_pos (Nat.cast_pos.mpr hn : (0 : ℤ) < n),
      1, Or.inr rfl, fun t₁ t₂ => hm _ _ _ t₁ t₂ ?_⟩
    rw [angleMean_literal_mode, angleMean_packetMass, angleMean_sin_packetMass]
    apply mul_neg_of_pos_of_neg h₀
    push_cast
    norm_num
    linarith

/-- The weight defect is exactly the commutator transported by the inverse
on the orthogonal complement of the kernel, before any estimate. -/
theorem local_weight_kernel_defect {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q μ R : Module.End ℂ H) [Q.ker.HasOrthogonalProjection]
    (hInv : ∀ y : H, R (Q y) = y - Q.ker.starProjection y) (u : Q.ker) :
    μ u - Q.ker.starProjection (μ u) = R ((Q * μ - μ * Q) u) := by
  have hu : Q (u : H) = 0 := u.property
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hu, map_zero, sub_zero, hInv]

/-- A point where the Hodge potential is nonzero forces exponential growth
of one of the two opposite-charge gauges as the charge magnitude grows. -/
theorem opposite_charge_gauge_size (p ψ : ℝ) :
    max ‖Complex.exp ((p * ψ : ℝ) : ℂ)‖ ‖Complex.exp ((-p * ψ : ℝ) : ℂ)‖ =
      Real.exp (|p| * |ψ|) := by
  rw [← abs_mul]
  simp only [Complex.norm_exp, Complex.ofReal_re, neg_mul]
  rcases le_total 0 (p * ψ) with h | h
  · rw [abs_of_nonneg h, max_eq_left (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonpos h, max_eq_right (Real.exp_le_exp.mpr (by linarith))]

end PeriodicAcoustic.SignedWeightObstruction


