import PeriodicAcoustic.R053GraphTransfer
import PeriodicAcoustic.R053KernelGraphSystem

/-! Exact omission for the distributional higher-rank directional equation. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace

/-- For a real positive bounded directional coefficient, bounded real
potential and nonreal shift, any nonzero distributional L² state forces
a resonance at an actual dual integer frequency. -/
theorem directional_resonance_of_distributional_kernel {d : Type*} [Fintype d]
    (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0) (B DB V : BoundedTorusMultiplier d)
    (u : TorusL2 d) (hu : u ≠ 0)
    (hB : InDirectionalGraph ω B.l2 DB.l2)
    (hEquation : DistributionalDirectionalEquation ω p τ B DB V u)
    (c : ℝ) (hc : 0 < c)
    (hBreal : ∀ᵐ x ∂torusMeasure d, B.value x = ((B.value x).re : ℂ))
    (hVreal : ∀ᵐ x ∂torusMeasure d, V.value x = ((V.value x).re : ℂ))
    (hBpos : ∀ᵐ x ∂torusMeasure d, c ≤ (B.value x).re) :
    ∃ n : d → ℤ, directionFrequency ω n = 2*p := by
  have hBfloor : ∀ᵐ x ∂torusMeasure d, c ≤ ‖B.value x‖ :=
    hBpos.mono fun x hx => hx.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  obtain ⟨w,du,_,dw,huGraph,_,hwGraph,hdu,hdw⟩ :=
    directional_kernel_graph_system ω p τ hτ B DB V u hB hEquation c hc hBfloor
  let a (x : UnitAddTorus d) := ((B.value x).re)⁻¹
  let b (x : UnitAddTorus d) := (V.value x).re
  have hdu' : ∀ᵐ x ∂torusMeasure d, du x =
      (a x : ℂ)*w x-((p : ℂ)*Complex.I-(τ : ℂ))*u x := by
    filter_upwards [hdu,hBreal] with x hx hb
    rw [hx,shiftConstant]
    change (B.value x)⁻¹*w x - ((p : ℂ)*Complex.I-(τ : ℂ))*u x =
      ((((B.value x).re)⁻¹ : ℝ) : ℂ)*w x - ((p : ℂ)*Complex.I-(τ : ℂ))*u x
    rw [Complex.ofReal_inv,← hb]
  have hdw' : ∀ᵐ x ∂torusMeasure d, dw x =
      (b x : ℂ)*u x-((p : ℂ)*Complex.I-(τ : ℂ))*w x := by
    filter_upwards [hdw,hVreal] with x hx hv
    change _ = ((V.value x).re : ℂ)*u x-((p : ℂ)*Complex.I-(τ : ℂ))*w x
    rw [← hv]
    exact hx
  have hbound : ∀ᵐ x ∂torusMeasure d, |a x+b x| ≤ c⁻¹+V.bound := by
    filter_upwards [hBpos,V.norm_le] with x hx hv
    have ha : |a x| ≤ c⁻¹ := by
      change |((B.value x).re)⁻¹| ≤ c⁻¹
      rw [abs_inv,abs_of_nonneg (hc.le.trans hx)]
      exact inv_anti₀ hc hx
    have hb : |b x| ≤ V.bound := (Complex.abs_re_le_norm _).trans hv
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  have hData := hasAELineCauchyData_of_directional_graph ω p τ a b u w du dw
    huGraph hwGraph hdu' hdw' _ hbound
  exact resonance_of_ae_line_cauchy_data ω p τ hτ u w hu hData

/-- The literal nonresonance test with real coefficient functions and their
bounded weak directional derivative. -/
theorem directional_distributional_kernel_eq_zero {d : Type*} [Fintype d]
    (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0)
    (hnonres : ∀ n : d → ℤ, directionFrequency ω n ≠ 2*p)
    (B DB V : UnitAddTorus d → ℝ)
    (hBm : AEStronglyMeasurable B (torusMeasure d)) (hDBm : AEStronglyMeasurable DB (torusMeasure d))
    (hVm : AEStronglyMeasurable V (torusMeasure d)) (KB KDB KV : ℝ)
    (hBK : ∀ᵐ x ∂torusMeasure d, |B x| ≤ KB)
    (hDBK : ∀ᵐ x ∂torusMeasure d, |DB x| ≤ KDB)
    (hVK : ∀ᵐ x ∂torusMeasure d, |V x| ≤ KV)
    (c : ℝ) (hc : 0 < c) (hBpos : ∀ᵐ x ∂torusMeasure d, c ≤ B x)
    (u : TorusL2 d)
    (hB : InDirectionalGraph ω (BoundedTorusMultiplier.ofReal B hBm KB hBK).l2
      (BoundedTorusMultiplier.ofReal DB hDBm KDB hDBK).l2)
    (hEquation : DistributionalDirectionalEquation ω p τ
      (BoundedTorusMultiplier.ofReal B hBm KB hBK) (BoundedTorusMultiplier.ofReal DB hDBm KDB hDBK)
      (BoundedTorusMultiplier.ofReal V hVm KV hVK) u) :
    u = 0 := by
  by_contra hu
  obtain ⟨n,hn⟩ := directional_resonance_of_distributional_kernel ω p τ hτ
    _ _ _ u hu hB hEquation c hc (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl) hBpos
  exact hnonres n hn


end PeriodicAcoustic.Remark053
