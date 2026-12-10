import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative passage from the Kuchment tail to the remote estimate used
in the proof of Armstrong–Kuusi–Smart, Theorem 1.5. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace PeriodicAcoustic.Remark041

variable {X : Type*} [NormedAddCommGroup X]

/-- Each prescribed exponential rate eventually bounds the solution's tail. -/
def ArbitraryExponentialDecay (u : X → ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → ‖u x‖ ≤ Real.exp (-A * ‖x‖)

/-- The tail with exponent strictly greater than one from Kuchment's theorem
implies arbitrary exponential decay, including the prefactor. -/
theorem arbitraryExponentialDecay_of_kuchment_tail {u : X → ℂ} {M γ : ℝ}
    (hγ : 1 < γ) (h : ∀ x, ‖u x‖ ≤ M * Real.exp (-(‖x‖ ^ γ))) :
    ArbitraryExponentialDecay u := by
  intro A _
  have he : ∀ᶠ r : ℝ in atTop, A + 1 ≤ r ^ (γ - 1) :=
    (tendsto_rpow_atTop (sub_pos.mpr hγ)).eventually (eventually_ge_atTop (A + 1))
  obtain ⟨R, hR⟩ := eventually_atTop.1 he
  refine ⟨max (max R M) 1, fun x hx => ?_⟩
  have hpot := hR ‖x‖ ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hM : M ≤ ‖x‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxpos : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  have hp : (A + 1) * ‖x‖ ≤ ‖x‖ ^ γ := by
    calc
      _ ≤ ‖x‖ ^ (γ - 1) * ‖x‖ := mul_le_mul_of_nonneg_right hpot (norm_nonneg _)
      _ = ‖x‖ ^ (γ - 1) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hxpos, sub_add_cancel]
  calc
    ‖u x‖ ≤ M * Real.exp (-(‖x‖ ^ γ)) := h x
    _ ≤ Real.exp ‖x‖ * Real.exp (-(‖x‖ ^ γ)) :=
      mul_le_mul_of_nonneg_right (hM.trans (by linarith [Real.add_one_le_exp ‖x‖]))
        (Real.exp_nonneg _)
    _ = Real.exp (‖x‖ - ‖x‖ ^ γ) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hp])

def exponentialLift (E : ℝ) (u : X → ℂ) (x : X) (s : ℝ) : ℂ :=
  (Real.exp (Real.sqrt E * s) : ℂ) * u x

variable [NormedSpace ℝ X]

/-- Any point in the cylinder over the remote ball of radius R, centred
at 2Re, has spatial distance greater than R from the origin. -/
theorem remote_spatial_norm_gt {e x : X} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 ≤ R)
    (hBall : ‖x - (2*R) • e‖ < R) : R < ‖x‖ := by
  have hcentre : ‖(2*R) • e‖ = 2*R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he, mul_one]
  have htri := norm_sub_norm_le ((2*R) • e) x
  rw [norm_sub_rev, hcentre] at htri
  linarith

/-- The checked exponential rate is valid throughout a cylinder containing
the remote Euclidean ball that appears in the cited proof. -/
theorem exponentialLift_remote_decay {u : X → ℂ} (hu : ArbitraryExponentialDecay u)
    {e : X} (he : ‖e‖ = 1) {E A : ℝ} (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, ∀ (x : X) (s : ℝ), ‖x - (2*R) • e‖ < R → |s| ≤ R →
      ‖exponentialLift E u x s‖ ≤ Real.exp (-A * R / 2) := by
  let B := A + Real.sqrt E + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨R₀, h₀⟩ := hu B hB
  filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
  intro x s hBall hs
  have hRn : 0 ≤ R := (le_max_right _ _).trans hR
  have hSpatial := remote_spatial_norm_gt he hRn hBall
  have hxu := h₀ x (((le_max_left _ _).trans hR).trans hSpatial.le)
  have hprod : Real.sqrt E * s + (-B * ‖x‖) ≤ Real.sqrt E * R + (-B * R) :=
    add_le_add
      (mul_le_mul_of_nonneg_left ((le_abs_self s).trans hs) (Real.sqrt_nonneg E))
      (mul_le_mul_of_nonpos_left hSpatial.le (neg_nonpos_of_nonneg hB.le))
  rw [exponentialLift, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (Real.sqrt E * s) * Real.exp (-B * ‖x‖) :=
      mul_le_mul_of_nonneg_left hxu (Real.exp_nonneg _)
    _ = Real.exp (Real.sqrt E * s + (-B * ‖x‖)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hprod.trans (by
      dsimp [B]
      nlinarith [mul_nonneg hA.le hRn]))

/-- On a probability measure, a uniform pointwise bound gives the same
normalized L² bound. This applies to the normalized measure on a remote ball. -/
theorem normalized_l2_le_of_bound {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {v : Y → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hint : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ B) :
    Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ B := by
  have hm := integral_mono_ae hint (integrable_const (B ^ 2)) (by
    filter_upwards [hv] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hI : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ B ^ 2 := by simpa using hm
  have hI0 : 0 ≤ ∫ x, ‖v x‖ ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  nlinarith [Real.sq_sqrt hI0, Real.sqrt_nonneg (∫ x, ‖v x‖ ^ 2 ∂μ)]

/-- The two cited analytical inputs are explicit. The Kuchment hypothesis
replaces a point-spectrum eigenfunction by a nonzero solution with the stated
tail. The AKS hypothesis is the remote estimate version of the vanishing step. -/
theorem excluded_pointSpectrum_of_cited_remote_inputs
    (Solves : ℝ → (X → ℂ) → Prop) (pointSpectrum : Set ℝ) {e : X} (he : ‖e‖ = 1)
    {E₀ A : ℝ} (hA : 0 < A)
    (hKuchment : ∀ E ∈ pointSpectrum, ∃ (u : X → ℂ) (M γ : ℝ),
      Solves E u ∧ u ≠ 0 ∧ 1 < γ ∧ ∀ x, ‖u x‖ ≤ M * Real.exp (-(‖x‖ ^ γ)))
    (hAKS : ∀ E ∈ Set.Icc 0 E₀, ∀ u, Solves E u →
      (∀ᶠ R : ℝ in atTop, ∀ (x : X) (s : ℝ), ‖x - (2*R) • e‖ < R → |s| ≤ R →
        ‖exponentialLift E u x s‖ ≤ Real.exp (-A * R / 2)) → u = 0) :
    Disjoint pointSpectrum (Set.Icc 0 E₀) := by
  apply Set.disjoint_left.2
  intro E hpoint hE
  obtain ⟨u, M, γ, hEq, hne, hγ, htail⟩ := hKuchment E hpoint
  exact hne (hAKS E hE u hEq
    (exponentialLift_remote_decay (arbitraryExponentialDecay_of_kuchment_tail hγ htail) he hA))

end PeriodicAcoustic.Remark041
