import PeriodicAcoustic.Class70OpticalStripUnivalence
import PeriodicAcoustic.Class70LayeredDrift

/-! The exact mean-subtracted drift has a periodic holomorphic primitive
whose restriction is the smooth physical shear. -/

noncomputable section

open UnitAddTorus MeasureTheory Set
open scoped ContDiff Interval

namespace PeriodicAcoustic.Class70

theorem exists_layeredComplexDriftShear
    (a : UnitAddCircle → ℝ) (v : UnitAddCircle → Fin 2 → ℝ)
    (ha : ∀ t, a t ≠ 0)
    (haS : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle)))
    (hvS : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => v (t : UnitAddCircle) j))
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (w : ℝ) (hw : 0 < w)
    (hA : AnalyticOnNhd ℂ A (opticalStrip w)) (hA₀ : ∀ z ∈ opticalStrip w, A z ≠ 0)
    (hV : ∀ j, AnalyticOnNhd ℂ (V j) (opticalStrip w))
    (hAP : ∀ z ∈ opticalStrip w, ∀ n : ℤ, A (z+(n : ℂ)) = A z)
    (hVP : ∀ j z, z ∈ opticalStrip w → ∀ n : ℤ, V j (z+(n : ℂ)) = V j z)
    (hAR : ∀ t : ℝ, A t = (a t : ℂ))
    (hVR : ∀ j (t : ℝ), V j t = (v t j : ℂ)) :
    ∃ (ψreal : Fin 2 → UnitAddCircle → ℝ) (ψ : Fin 2 → ℂ → ℂ),
      (∀ j, ContDiff ℝ ∞ (fun t : ℝ => ψreal j (t : UnitAddCircle))) ∧
      (∀ j (x : Cell), realCoordinateDeriv 0 (fun y : Cell => ψreal j (y 0)) x =
        layeredMeanDrift a v j-v (x 0) j/a (x 0)) ∧
      (∀ j, AnalyticOnNhd ℂ (ψ j) (opticalStrip w)) ∧
      (∀ j z, z ∈ opticalStrip w →
        HasDerivAt (ψ j) ((layeredMeanDrift a v j : ℂ)-V j z/A z) z) ∧
      (∀ j z, z ∈ opticalStrip w → ∀ n : ℤ, ψ j (z+(n : ℂ)) = ψ j z) ∧
      ∀ j (t : ℝ), ψ j t = (ψreal j t : ℂ) := by
  let b (j : Fin 2) (t : ℝ) := v (t : UnitAddCircle) j/a (t : UnitAddCircle)
  let B (j : Fin 2) (z : ℂ) := (layeredMeanDrift a v j : ℂ)-V j z/A z
  have hb (j : Fin 2) : ContDiff ℝ ∞ (b j) := (hvS j).div haS (fun t => ha t)
  have hbP (j : Fin 2) : Function.Periodic (fun t : ℝ => layeredMeanDrift a v j-b j t) 1 := by
    intro t
    simp only [b,AddCircle.coe_add_period]
  have hMean (j : Fin 2) : (∫ t : ℝ in 0..1, layeredMeanDrift a v j-b j t) = 0 := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      ((hb j).continuous.intervalIntegrable 0 1)]
    simp [layeredMeanDrift,b]
  have he (j : Fin 2) : ∃ p : ℝ → ℝ, Function.Periodic p 1 ∧ ContDiff ℝ ∞ p ∧
      ∀ t, HasDerivAt p (layeredMeanDrift a v j-b j t) t :=
    exists_smooth_periodic_primitive _ (contDiff_const.sub (hb j)) (hbP j) (hMean j)
  choose p hpP hpS hpD using he
  let p₀ (j : Fin 2) (t : ℝ) := p j t-p j 0
  have hp₀P (j : Fin 2) : Function.Periodic (p₀ j) 1 := by
    intro t
    simp only [p₀,hpP j t]
  have hp₀D (j : Fin 2) (t : ℝ) : HasDerivAt (p₀ j) (layeredMeanDrift a v j-b j t) t :=
    (hpD j t).sub_const _
  have hB (j : Fin 2) : AnalyticOnNhd ℂ (B j) (opticalStrip w) := fun z hz =>
    analyticAt_const.sub ((hV j z hz).div (hA z hz) (hA₀ z hz))
  have hBP (j : Fin 2) (z : ℂ) (hz : z ∈ opticalStrip w) (n : ℤ) :
      B j (z+(n : ℂ)) = B j z := by simp only [B,hAP z hz n,hVP j z hz n]
  have hBR (j : Fin 2) (t : ℝ) : B j t = ((layeredMeanDrift a v j-b j t : ℝ) : ℂ) := by
    simp only [B,b,hAR,hVR,Complex.ofReal_sub,Complex.ofReal_div]
  have hPrim (j : Fin 2) : ∃ F : ℂ → ℂ, F 0 = 0 ∧
      ∀ z ∈ opticalStrip w, HasDerivAt F (B j z) z :=
    exists_opticalStripPrimitive ((hB j).differentiableOn)
  choose F hF₀ hFD using hPrim
  have hF (j : Fin 2) : AnalyticOnNhd ℂ (F j) (opticalStrip w) :=
    (show DifferentiableOn ℂ (F j) (opticalStrip w) from fun z hz =>
      (hFD j z hz).differentiableAt.differentiableWithinAt).analyticOnNhd (isOpen_opticalStrip w)
  have hFR (j : Fin 2) (t : ℝ) : F j t = (p₀ j t : ℂ) := by
    have hf (x : ℝ) : HasDerivAt (fun y : ℝ => F j y)
        ((layeredMeanDrift a v j-b j x : ℝ) : ℂ) x := by
      simpa only [hBR] using (hFD j _ (ofReal_mem_opticalStrip hw x)).comp_ofReal
    have hg (x : ℝ) : HasDerivAt (fun y : ℝ => (p₀ j y : ℂ))
        ((layeredMeanDrift a v j-b j x : ℝ) : ℂ) x := (hp₀D j x).ofReal_comp
    have he := isOpen_univ.eqOn_of_deriv_eq (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
      (fun x _ => (hf x).deriv.trans (hg x).deriv.symm)
      (mem_univ (0 : ℝ)) (by simp only [Complex.ofReal_zero,hF₀,p₀,sub_self])
    exact he (mem_univ t)
  have hFP (j : Fin 2) (z : ℂ) (hz : z ∈ opticalStrip w) (n : ℤ) :
      F j (z+(n : ℂ)) = F j z := by
    let G (y : ℂ) := F j (y+(n : ℂ))
    have hG (y : ℂ) (hy : y ∈ opticalStrip w) : HasDerivAt G (B j y) y := by
      simpa only [G,Function.comp_def,id_eq,mul_one,hBP j y hy n] using!
        (hFD j _ (add_int_mem_opticalStrip hy n)).comp y ((hasDerivAt_id y).add_const (n : ℂ))
    have hzero : (0 : ℂ) ∈ opticalStrip w := by simpa only [Complex.ofReal_zero] using ofReal_mem_opticalStrip hw 0
    have hpInt : p₀ j (n : ℝ) = 0 := by
      have hp := (hp₀P j).int_mul n 0
      simpa only [mul_one,zero_add,p₀,sub_self] using hp
    have h0 : G 0 = F j 0 := by
      simp only [G,zero_add,hF₀,← Complex.ofReal_intCast,hFR,hpInt,Complex.ofReal_zero]
    exact (isOpen_opticalStrip w).eqOn_of_deriv_eq (convex_opticalStrip w).isPreconnected
      (fun y hy => (hG y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hFD j y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hG y hy).deriv.trans (hFD j y hy).deriv.symm) hzero h0 hz
  refine ⟨fun j => (hp₀P j).lift,F,fun j => ?_,fun j x => ?_,hF,hFD,hFP,fun j t => ?_⟩
  · simpa only [Function.Periodic.lift_coe] using (hpS j).sub contDiff_const
  · obtain ⟨z,rfl⟩ := torusProjection_quotient.surjective x
    have h : HasDerivAt (fun t : ℝ => p₀ j (z 0+t)) (layeredMeanDrift a v j-b j (z 0)) 0 := by
      have h₀ : HasDerivAt (fun t : ℝ => z 0+t) 1 0 := (hasDerivAt_id 0).const_add _
      simpa only [Function.comp_def,add_zero,mul_one] using (hp₀D j (z 0+0)).comp 0 h₀
    unfold realCoordinateDeriv
    have hPath : (fun t : ℝ => (hp₀P j).lift ((torusProjection z+coordinateShift 0 t) 0)) =
        fun t : ℝ => p₀ j (z 0+t) := by
      funext t
      simp only [Pi.add_apply,torusProjection,coordinateShift,Pi.single_eq_same,← AddCircle.coe_add,
        Function.Periodic.lift_coe]
    rw [hPath]
    exact h.deriv
  · simpa only [Function.Periodic.lift_coe] using hFR j t

end PeriodicAcoustic.Class70
