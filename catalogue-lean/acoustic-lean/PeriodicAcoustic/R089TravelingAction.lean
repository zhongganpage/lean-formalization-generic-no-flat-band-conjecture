import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The scalar traveling root and its exact mean under the marked angle change. -/

noncomputable section

open MeasureTheory Set
open scoped Interval BigOperators

namespace PeriodicAcoustic.R089

def directionalMixed {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (c x : V) : ℂ := B c x/B c c

def directionalSchur {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (c x : V) : ℂ :=
  B x x/B c c - (directionalMixed B c x)^2

/-- Complete the normalized Schur square along the single traveling
direction, preserving the complex bilinear quadratic symbol. -/
theorem directionalSquare {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (c x : V) (q : ℂ)
    (hs : B x c = B c x) (hc : B c c ≠ 0) :
    B (x+q • c) (x+q • c) =
      B c c*((q+directionalMixed B c x)^2+directionalSchur B c x) := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs,
    directionalSchur,directionalMixed]
  field_simp [hc]
  ring

theorem selectedDirectionalRoot {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (c x : V) (r : ℂ)
    (hs : B x c = B c x) (hc : B c c ≠ 0) (hr : r^2 = -directionalSchur B c x) :
    let q := -directionalMixed B c x+r
    B (x+q • c) (x+q • c) = 0 := by
  dsimp only
  rw [directionalSquare B c x _ hs hc,neg_add_cancel_comm,hr,neg_add_cancel,mul_zero]

theorem weightedLaw_mean_eq {A : Type*} [MeasurableSpace A]
    {μ₁ μ₂ : Measure ℝ} (shape₁ shape₂ : ℝ → A)
    (h₁ : Measurable shape₁) (h₂ : Measurable shape₂)
    (hlaw : Measure.map shape₁ μ₁ = Measure.map shape₂ μ₂)
    {f : A → ℂ} (hf : AEStronglyMeasurable f (Measure.map shape₂ μ₂)) :
    (∫ θ, f (shape₁ θ) ∂μ₁) = ∫ θ, f (shape₂ θ) ∂μ₂ := by
  have hf₁ : AEStronglyMeasurable f (Measure.map shape₁ μ₁) := hlaw ▸ hf
  rw [← integral_map h₁.aemeasurable hf₁,← integral_map h₂.aemeasurable hf,hlaw]

/-- Once a branch of the square root is selected, the directional root
mean depends only on the mixed-vector mean and the square-root action. -/
theorem selectedRoot_intervalMean (m r : ℝ → ℂ)
    (hm : IntervalIntegrable m volume 0 1) (hr : IntervalIntegrable r volume 0 1) :
    (∫ θ in (0 : ℝ)..1, -m θ+r θ) =
      -(∫ θ in (0 : ℝ)..1, m θ)+(∫ θ in (0 : ℝ)..1, r θ) := by
  rw [intervalIntegral.integral_add (f := fun t => -m t) (g := r) hm.neg hr,
    intervalIntegral.integral_neg (f := m)]

theorem mixedDirectionalMean {ι : Type*} [Fintype ι] (v : ℝ → ι → ℂ)
    (Q : ι → ℂ) (hv : ∀ j, IntervalIntegrable (fun t => v t j) volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ j, v t j*Q j) = ∑ j, (∫ t in (0 : ℝ)..1, v t j)*Q j := by
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl (fun j _ => intervalIntegral.integral_mul_const _ _)
  · exact fun j _ => (hv j).mul_const (Q j)

def transportedDerivative (e : ℝ ≃o ℝ) (Δ : ℝ → ℝ) (g : ℝ → ℂ) (S : ℝ) : ℂ :=
  g (e.symm S)/(Δ (e.symm S) : ℂ)

/-- The mark Jacobian divides the new angle derivative and cancels
against the integration density of the same marked point map. -/
theorem transportedDerivative_integral (e : ℝ ≃o ℝ) (Δ : ℝ → ℝ) (g : ℝ → ℂ)
    (he : ∀ t, HasDerivAt e (Δ t) t) (hΔ : Continuous Δ) (hpos : ∀ t, 0 < Δ t)
    (hg : Continuous g) :
    (∫ S in e 0..e 1, transportedDerivative e Δ g S) = ∫ θ in (0 : ℝ)..1, g θ := by
  have hInv : Continuous e.symm := e.symm.continuous
  have hT : Continuous (transportedDerivative e Δ g) :=
    (hg.comp hInv).div (Complex.continuous_ofReal.comp (hΔ.comp hInv))
      (fun S => Complex.ofReal_ne_zero.mpr (hpos _).ne')
  apply Complex.ext
  · change RCLike.re (∫ S in e 0..e 1, transportedDerivative e Δ g S) =
      RCLike.re (∫ θ in (0 : ℝ)..1, g θ)
    rw [← intervalIntegral.intervalIntegral_re (hT.intervalIntegrable _ _),
      ← intervalIntegral.intervalIntegral_re (hg.intervalIntegrable _ _)]
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (fun t _ => he t) hΔ.continuousOn (Complex.continuous_re.comp hT)
    simp only [Function.comp_def] at h
    change (∫ S in e 0..e 1, (transportedDerivative e Δ g S).re) =
      ∫ θ in (0 : ℝ)..1, (g θ).re
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [transportedDerivative,OrderIso.symm_apply_apply,Complex.div_ofReal_re]
    exact div_mul_cancel₀ _ (hpos t).ne'
  · change RCLike.im (∫ S in e 0..e 1, transportedDerivative e Δ g S) =
      RCLike.im (∫ θ in (0 : ℝ)..1, g θ)
    rw [← intervalIntegral.intervalIntegral_im (hT.intervalIntegrable _ _),
      ← intervalIntegral.intervalIntegral_im (hg.intervalIntegrable _ _)]
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (fun t _ => he t) hΔ.continuousOn (Complex.continuous_im.comp hT)
    simp only [Function.comp_def] at h
    change (∫ S in e 0..e 1, (transportedDerivative e Δ g S).im) =
      ∫ θ in (0 : ℝ)..1, (g θ).im
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [transportedDerivative,OrderIso.symm_apply_apply,Complex.div_ofReal_im]
    exact div_mul_cancel₀ _ (hpos t).ne'

theorem transportedZeroMean (e : ℝ ≃o ℝ) (Δ : ℝ → ℝ) (q m : ℝ → ℂ)
    (he : ∀ t, HasDerivAt e (Δ t) t) (hΔ : Continuous Δ) (hpos : ∀ t, 0 < Δ t)
    (hq : Continuous q) (hm : Continuous m)
    (hmean : (∫ θ in (0 : ℝ)..1, q θ) = ∫ θ in (0 : ℝ)..1, m θ) :
    (∫ S in e 0..e 1, transportedDerivative e Δ (fun t => q t-m t) S) = 0 := by
  rw [transportedDerivative_integral e Δ (fun t => q t-m t) he hΔ hpos (hq.sub hm),
    intervalIntegral.integral_sub (f := q) (g := m) (hq.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
    hmean,sub_self]

/-- The normalized transpose of the marked differential maps the
new-time corrected root back to the physical directional root. -/
theorem rankOneMarkedDerivative_root {V : Type*} [AddCommGroup V] [Module ℂ V]
    (j : V →ₗ[ℂ] ℂ) (c Q : V) (q : ℂ) (hΔ : 1+j c ≠ 0) :
    let q' := (q-j Q)/(1+j c)
    let P := Q+q' • c
    P+(j P) • c = Q+q • c := by
  let q' := (q-j Q)/(1+j c)
  change Q+q' • c+(j (Q+q' • c)) • c = Q+q • c
  rw [map_add,map_smul,smul_eq_mul,add_assoc,← add_smul]
  congr 2
  unfold q'
  field_simp [hΔ]
  ring

end PeriodicAcoustic.R089
