import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A quantitative estimate in the two normal coordinates gives the
quadratic sublevel measure used at the end of the phase comparison. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class20

/-- A uniform perturbation of an invertible derivative on a convex
normal-coordinate slice gives an inverse-Lipschitz bound there. -/
theorem normal_inverseLipschitz_of_derivative_closeness
    (F : (ℝ × ℝ) → ℂ) (D : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℂ)
    (A : (ℝ × ℝ) →L[ℝ] ℂ) (V : Set (ℝ × ℝ)) (hV : Convex ℝ V)
    (a ε : ℝ) (hε : ε < a) (hLower : ∀ u, a * ‖u‖ ≤ ‖A u‖)
    (hDeriv : ∀ u ∈ V, HasFDerivWithinAt F (D u) V u)
    (hNear : ∀ u ∈ V, ‖D u - A‖ ≤ ε) {u v : ℝ × ℝ} (hu : u ∈ V) (hv : v ∈ V) :
    dist u v ≤ (a-ε)⁻¹ * ‖F u - F v‖ := by
  have hDiff := hV.norm_image_sub_le_of_norm_hasFDerivWithin_le' hDeriv hNear hv hu
  have hNorm : ‖A (u-v)‖ ≤ ‖F u - F v‖ + ‖F u - F v - A (u-v)‖ := by
    calc
      _ = ‖(F u - F v) - (F u - F v - A (u-v))‖ := by
        rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hLower' := (hLower (u-v)).trans (hNorm.trans (add_le_add le_rfl hDiff))
  rw [dist_eq_norm, inv_mul_eq_div]
  apply (le_div_iff₀ (sub_pos.mpr hε)).mpr
  linarith only [hLower']

private theorem measure_normalSquare_of_diameter (S : Set (ℝ × ℝ)) (R : ℝ)
    (hDiam : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ R) :
    ((volume : Measure ℝ).prod volume) S ≤ (ENNReal.ofReal (2*R))^2 := by
  by_cases hs : S.Nonempty
  · obtain ⟨v,hv⟩ := hs
    let U := Icc (v.1-R) (v.1+R) ×ˢ Icc (v.2-R) (v.2+R)
    have hSU : S ⊆ U := by
      intro u hu
      have h := hDiam u hu v hv
      rw [Prod.dist_eq] at h
      have h₁ := (le_max_left _ _).trans h
      have h₂ := (le_max_right _ _).trans h
      rw [Real.dist_eq] at h₁ h₂
      exact ⟨⟨by linarith only [(abs_le.mp h₁).1], by linarith only [(abs_le.mp h₁).2]⟩,
        ⟨by linarith only [(abs_le.mp h₂).1], by linarith only [(abs_le.mp h₂).2]⟩⟩
    apply (measure_mono hSU).trans_eq
    unfold U
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      show (v.1+R)-(v.1-R) = 2*R by ring,
      show (v.2+R)-(v.2-R) = 2*R by ring, pow_two]
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty]
    exact bot_le

/-- Within a measurable normal-coordinate chart, each small-diagonal
slice has quadratic area. The angular measure contributes its own
factor and requires no angular inverse-Lipschitz condition. -/
theorem quadratic_sublevel_measure_of_inverseLipschitz
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (U : Set Y)
    (D : Set (Y × (ℝ × ℝ))) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (hAngle : ∀ z ∈ D, z.1 ∈ U)
    (F : Y × (ℝ × ℝ) → ℂ) (hF : Measurable (fun z => ‖F z‖)) (L s : ℝ) (hL : 0 ≤ L)
    (hCo : ∀ y u v, (y,u) ∈ D → (y,v) ∈ D →
      dist u v ≤ L * ‖F (y,u) - F (y,v)‖) :
    (μ.prod ((volume : Measure ℝ).prod volume)) {z ∈ D | ‖F z‖ < s} ≤
      μ U * (ENNReal.ofReal (4*L*s))^2 := by
  let W : Set (Y × (ℝ × ℝ)) := {z ∈ D | ‖F z‖ < s}
  let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let C := (ENNReal.ofReal (4*L*s))^2
  have hW : MeasurableSet W := hD.inter (measurableSet_lt hF measurable_const)
  have hSection (y : Y) : ν (Prod.mk y ⁻¹' W) ≤ U.indicator (fun _ => C) y := by
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      have hDiam (u : ℝ × ℝ) (hu : u ∈ Prod.mk y ⁻¹' W)
          (v : ℝ × ℝ) (hv : v ∈ Prod.mk y ⁻¹' W) : dist u v ≤ 2*L*s := by
        have hu' : (y,u) ∈ D ∧ ‖F (y,u)‖ < s := hu
        have hv' : (y,v) ∈ D ∧ ‖F (y,v)‖ < s := hv
        have hDiff := (norm_sub_le (F (y,u)) (F (y,v))).trans
          (le_of_lt (add_lt_add hu'.2 hv'.2))
        exact (hCo y u v hu'.1 hv'.1).trans ((mul_le_mul_of_nonneg_left hDiff hL).trans_eq (by ring))
      exact (measure_normalSquare_of_diameter _ _ hDiam).trans_eq (by
        dsimp only [C]
        rw [show (2 : ℝ)*(2*L*s) = 4*L*s by ring])
    · rw [Set.indicator_of_notMem hy]
      have hEmpty : Prod.mk y ⁻¹' W = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hu' : (y,u) ∈ D ∧ ‖F (y,u)‖ < s := hu
        exact hy (hAngle (y,u) hu'.1)
      rw [hEmpty, measure_empty]
  calc
    _ = ∫⁻ y, ν (Prod.mk y ⁻¹' W) ∂μ := Measure.prod_apply hW
    _ ≤ ∫⁻ y, U.indicator (fun _ => C) y ∂μ := lintegral_mono hSection
    _ = _ := by rw [lintegral_indicator_const hU, mul_comm]

end PeriodicAcoustic.Class20
