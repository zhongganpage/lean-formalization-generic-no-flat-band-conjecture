import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Strict contrasts for the two frozen weighted moment products. -/

noncomputable section

open Filter MeasureTheory

namespace PeriodicAcoustic.Remark098

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Positive weighted variance makes the axial product strictly larger than its constant-profile value. -/
theorem reciprocal_moment_product_gt_one (s : X → ℝ) (hs : ∀ x, 0 < s x)
    (hi : Integrable s μ) (hr : Integrable (fun x => (s x)⁻¹) μ)
    (hn : ∀ c : ℝ, ¬s =ᵐ[μ] fun _ => c) :
    1 < (∫ x, s x ∂μ) * (∫ x, (s x)⁻¹ ∂μ) := by
  let m := ∫ x, s x ∂μ
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hs x).le) hi).2
    have h : Function.support s = Set.univ := Set.eq_univ_of_forall (fun x => (hs x).ne')
    rw [h,measure_univ]
    exact zero_lt_one
  let g (x : X) := (s x-m)^2 / s x
  have hE : g = fun x => s x - 2*m + m^2*(s x)⁻¹ := by
    funext x
    unfold g
    field_simp [(hs x).ne']
    ring
  have hs' : Integrable (fun x => s x-2*m) μ := hi.sub (integrable_const _)
  have hr' : Integrable (fun x => m^2*(s x)⁻¹) μ := hr.const_mul _
  have hg : Integrable g μ := hE.symm ▸ hs'.add hr'
  have hgp : ∀ x, 0 ≤ g x := fun x => div_nonneg (sq_nonneg _) (hs x).le
  have hgn : (∫ x, g x ∂μ) ≠ 0 := by
    intro h0
    have ha := (integral_eq_zero_iff_of_nonneg hgp hg).mp h0
    apply hn m
    filter_upwards [ha] with x hx
    change (s x-m)^2 / s x = 0 at hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right (hs x).ne'))
  have hpos : 0 < ∫ x, g x ∂μ := lt_of_le_of_ne (integral_nonneg hgp) (Ne.symm hgn)
  have hval : (∫ x, g x ∂μ) = m * (m * (∫ x, (s x)⁻¹ ∂μ) - 1) := by
    rw [hE,integral_add hs' hr',integral_sub hi (integrable_const _),integral_const,integral_const_mul]
    simp only [probReal_univ,one_smul]
    change m - 2*m + m^2*(∫ x, (s x)⁻¹ ∂μ) = _
    ring
  rw [hval] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos hm.le)

/-- For `A = s²-u`, the transverse product lies strictly below the mean of `A`.
This separates it from its asymptotic value by the very same weighted variance. -/
theorem weighted_reciprocal_product_lt_mean (s A : X → ℝ) {u : ℝ} (hu : 0 < u)
    (hs : ∀ x, 0 < s x) (hA : ∀ x, A x = s x^2 - u)
    (hi : Integrable s μ) (hr : Integrable (fun x => (s x)⁻¹) μ)
    (hsq : Integrable (fun x => s x^2) μ)
    (hn : ∀ c : ℝ, ¬s =ᵐ[μ] fun _ => c) :
    (∫ x, s x ∂μ) * (∫ x, A x/(s x) ∂μ) < ∫ x, A x ∂μ := by
  let m := ∫ x, s x ∂μ
  have hrec : 1 < m*(∫ x, (s x)⁻¹ ∂μ) := reciprocal_moment_product_gt_one μ s hs hi hr hn
  have hK : (∫ x, A x/(s x) ∂μ) = m-u*(∫ x, (s x)⁻¹ ∂μ) := by
    have heq : (fun x => A x/(s x)) = fun x => s x-u*(s x)⁻¹ := by
      funext x
      rw [hA x]
      field_simp [(hs x).ne']
    rw [heq,integral_sub hi (hr.const_mul u),integral_const_mul]
  have hAm : (∫ x, A x ∂μ) = (∫ x, s x^2 ∂μ) - u := by
    simp_rw [hA]
    rw [integral_sub hsq (integrable_const _),integral_const]
    simp only [probReal_univ,one_smul]
  have hvar : m^2 ≤ ∫ x, s x^2 ∂μ := by
    have h' : 0 ≤ (∫ x, (s x-m)^2 ∂μ) := integral_nonneg (fun x => sq_nonneg _)
    have heq : (fun x => (s x-m)^2) = fun x => s x^2 - 2*m*s x + m^2 := by funext x; ring
    have hmul : Integrable (fun x => 2*m*s x) μ := hi.const_mul _
    have hdif : Integrable (fun x => s x^2 - 2*m*s x) μ := hsq.sub hmul
    rw [heq,integral_add hdif (integrable_const _),integral_sub hsq hmul,
      integral_const_mul,integral_const] at h'
    simp only [probReal_univ,one_smul] at h'
    change 0 ≤ (∫ x, s x^2 ∂μ) - 2*m*m + m^2 at h'
    nlinarith
  rw [hK,hAm]
  change m*(m-u*(∫ x, (s x)⁻¹ ∂μ)) < (∫ x, s x^2 ∂μ)-u
  have hpos := mul_pos hu (sub_pos.mpr hrec)
  nlinarith


end PeriodicAcoustic.Remark098
