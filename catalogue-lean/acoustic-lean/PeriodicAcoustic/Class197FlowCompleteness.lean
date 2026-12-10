import PeriodicAcoustic.Class197FlowModes
import Mathlib.Analysis.Fourier.AddCircle

/-! Fourier completeness for the weighted period-average projections. -/

noncomputable section

open MeasureTheory Set
open scoped Interval InnerProductSpace

namespace PeriodicAcoustic.Class197

private theorem fourier_mode_phase {T : ℝ} (hT : T ≠ 0) (j : ℤ) (a : ℝ) :
    fourier (-j) (a : AddCircle T) = flowPhase (-(flowFrequency T 0 j)*a) := by
  rw [fourier_coe_apply]
  unfold flowPhase flowFrequency
  push_cast
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hT]
  ring

/-- A continuous endpoint-compatible scalar function with vanishing modal
integrals vanishes at the marked origin. -/
private theorem zero_at_origin_of_modal_integrals {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ)
    (hc : Continuous f) (hperiod : f 0 = f T)
    (hcoeff : ∀ j : ℤ, (∫ a in (0:ℝ)..T, flowPhase (-(flowFrequency T 0 j)*a)*f a) = 0) :
    f 0 = 0 := by
  let _ : Fact (0 < T) := ⟨hT⟩
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T 0 f,
    AddCircle.liftIco_zero_continuous hperiod hc.continuousOn⟩
  have hF (a : ℝ) (ha : a ∈ Ico 0 T) : F (a : AddCircle T) = f a :=
    AddCircle.liftIco_zero_coe_apply ha
  have hco (j : ℤ) : fourierCoeff F j = 0 := by
    rw [fourierCoeff_eq_intervalIntegral F j 0,zero_add]
    have hInt : (∫ a in (0:ℝ)..T, fourier (-j) (a : AddCircle T) • F (a : AddCircle T)) =
        ∫ a in (0:ℝ)..T, flowPhase (-(flowFrequency T 0 j)*a)*f a := by
      apply intervalIntegral.integral_congr_Ioo_of_le hT.le
      intro a ha
      change fourier (-j) (a : AddCircle T) • F (a : AddCircle T) =
        flowPhase (-(flowFrequency T 0 j)*a)*f a
      rw [fourier_mode_phase hT.ne', hF a ⟨ha.1.le,ha.2⟩, smul_eq_mul]
    rw [hInt,hcoeff,smul_zero]
  have hAll : fourierCoeff F = 0 := funext hco
  have hs := has_pointwise_sum_fourier_series_of_summable (f := F)
    (by rw [hAll]; exact summable_zero) (0 : AddCircle T)
  simp only [hco,zero_smul] at hs
  have hZero : F (0 : AddCircle T) = 0 := hs.unique hasSum_zero
  change F ((0:ℝ) : AddCircle T) = 0 at hZero
  rwa [hF 0 ⟨le_rfl,hT⟩] at hZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ)

/-- The projection ranges have trivial common orthogonal complement. -/
theorem eq_zero_of_inner_flowProjection_zero (hT : 0 < T) (u : H)
    (h : ∀ j : ℤ, inner ℂ u (flowProjection U j u) = 0) : u = 0 := by
  let f (a : ℝ) := innerSL ℂ u (flowOrbit U 0 u a)
  have hC : Continuous f := (innerSL ℂ u).continuous.comp (continuous_flowOrbit U 0 u)
  have hp : f 0 = f T := by
    have hp' := flowOrbit_periodic U hT.ne' 0 u 0
    simp only [zero_add] at hp'
    exact congrArg (innerSL ℂ u) hp'.symm
  have hc (j : ℤ) (a : ℝ) : flowPhase (-(flowFrequency T 0 j)*a)*f a =
      innerSL ℂ u (flowOrbit U j u a) := by
    unfold f flowOrbit
    simp only [map_smul,smul_eq_mul,← mul_assoc,← flowPhase_add]
    congr 1
    congr 1
    unfold flowFrequency
    push_cast
    ring
  have hCoeff (j : ℤ) : (∫ a in (0:ℝ)..T, flowPhase (-(flowFrequency T 0 j)*a)*f a) = 0 := by
    have hInner := h j
    change (innerSL ℂ u) (((T⁻¹:ℝ):ℂ) • ∫ a in (0:ℝ)..T, flowOrbit U j u a) = 0 at hInner
    rw [map_smul,← (innerSL ℂ u).intervalIntegral_comp_comm
      ((continuous_flowOrbit U j u).intervalIntegrable _ _), smul_eq_mul] at hInner
    have hInt := (mul_eq_zero.mp hInner).resolve_left (by exact_mod_cast inv_ne_zero hT.ne')
    simpa only [hc] using hInt
  have hzero := zero_at_origin_of_modal_integrals hT f hC hp hCoeff
  change inner ℂ u (flowOrbit U 0 u 0) = 0 at hzero
  simp only [flowOrbit,mul_zero,flowPhase_zero,one_smul,U.zero_apply] at hzero
  exact inner_self_eq_zero.mp hzero

theorem eq_zero_of_flowProjection_zero (hT : 0 < T) (u : H)
    (h : ∀ j : ℤ, flowProjection U j u = 0) : u = 0 :=
  eq_zero_of_inner_flowProjection_zero U hT u (fun j => by rw [h j,inner_zero_right])

end PeriodicAcoustic.Class197
