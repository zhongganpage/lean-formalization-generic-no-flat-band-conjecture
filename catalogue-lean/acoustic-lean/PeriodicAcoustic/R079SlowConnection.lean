import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Centering the leading slow connection on a supplied real optical chart. -/

noncomputable section

open MeasureTheory

namespace PeriodicAcoustic.Remark079

/-- The derivative prescribed by Class 342 has zero slow mean, so it has
a periodic angle-independent primitive with zero slow mean. -/
theorem exists_periodic_slow_phase {μ : ℝ → ℂ}
    (hc : Continuous μ) (hp : Function.Periodic μ 1) :
    ∃ C : ℝ → ℂ, Function.Periodic C 1 ∧ (∫ t in (0 : ℝ)..1, C t) = 0 ∧
      ∀ t, HasDerivAt C ((∫ s in (0 : ℝ)..1, μ s)-μ t) t := by
  let m := ∫ s in (0 : ℝ)..1, μ s
  let g (t : ℝ) := m-μ t
  let F (t : ℝ) := ∫ s in (0 : ℝ)..t, g s
  have hg : Continuous g := continuous_const.sub hc
  have hgper : Function.Periodic g 1 := fun t => by simp only [g, hp t]
  have hgm : F 1 = 0 := by
    unfold F g
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _)]
    simp [m]
  have hF (t : ℝ) : HasDerivAt F (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hFper : Function.Periodic F 1 := by
    intro t
    have hunit : (∫ s in t..t+1, g s) = F 1 := by
      simpa only [zero_add, F] using hgper.intervalIntegral_add_eq t 0
    change (∫ s in (0 : ℝ)..t+1, g s) = F t
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 t)
      (hg.intervalIntegrable t (t+1)), hunit, hgm, add_zero]
  let C (t : ℝ) := F t - ∫ s in (0 : ℝ)..1, F s
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  refine ⟨C,fun t => by simp only [C,hFper t],?_,fun t => (hF t).sub_const _⟩
  unfold C
  rw [intervalIntegral.integral_sub (hFc.intervalIntegrable _ _) intervalIntegrable_const]
  simp

/-- The degree-one real chart preserves fast averages after inserting its
Jacobian. The lower endpoint of the transported period can be arbitrary. -/
theorem optical_real_chart_fastMean (e : ℝ ≃ₜ ℝ) (J : ℝ → ℝ)
    (hJ : Continuous J) (he : ∀ v, HasDerivAt e (J v) v)
    (hperiod : ∀ v, e (v+1) = e v+1)
    (f : ℝ → ℂ) (hf : Continuous f) (hfp : Function.Periodic f 1) :
    (∫ y in (0 : ℝ)..1, f (e.symm y)) = ∫ v in (0 : ℝ)..1, f v * (J v : ℂ) := by
  let g (y : ℝ) := f (e.symm y)
  have hg : Continuous g := hf.comp e.symm.continuous
  have hgp : Function.Periodic g 1 := by
    intro y
    have hInv : e.symm (y+1) = e.symm y+1 := by
      apply e.injective
      rw [e.apply_symm_apply,hperiod,e.apply_symm_apply]
    simp only [g,hInv,hfp (e.symm y)]
  have h1 : e 1 = e 0+1 := by simpa only [zero_add] using hperiod 0
  have hsub := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := 1)
    (fun v _ => he v) hJ.continuousOn hg
  calc
    _ = ∫ y in e 0..e 1, g y := by
      rw [h1]
      simpa only [g,zero_add] using (hgp.intervalIntegral_add_eq (e 0) 0).symm
    _ = _ := by
      rw [← hsub]
      apply intervalIntegral.integral_congr
      intro v _
      simp only [Function.comp_apply,g,e.symm_apply_apply,Complex.real_smul,mul_comm]

/-- The transported time derivative's fast average is stationary once its
weighted zero mode is centered. This identity applies to the real section
before the complex contour continuation used in the optical comparison. -/
theorem exists_centered_optical_real_fastMean
    (e : ℝ → ℝ ≃ₜ ℝ) (J : ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℂ)
    (hJ : ∀ t, Continuous (J t)) (he : ∀ t v, HasDerivAt (e t) (J t v) v)
    (hperiod : ∀ t v, e t (v+1) = e t v+1)
    (hP : ∀ t, Continuous (P t)) (hPper : ∀ t, Function.Periodic (P t) 1)
    (hm : Continuous (fun t => ∫ v in (0 : ℝ)..1, P t v*(J t v : ℂ)))
    (hmp : Function.Periodic (fun t => ∫ v in (0 : ℝ)..1, P t v*(J t v : ℂ)) 1) :
    ∃ C : ℝ → ℂ, Function.Periodic C 1 ∧ (∫ t in (0 : ℝ)..1, C t) = 0 ∧
      ∀ t, (∫ y in (0 : ℝ)..1, P t ((e t).symm y)+deriv C t) =
        ∫ s in (0 : ℝ)..1, (∫ v in (0 : ℝ)..1, P s v*(J s v : ℂ)) := by
  obtain ⟨C,hCp,hCm,hCD⟩ := exists_periodic_slow_phase hm hmp
  refine ⟨C,hCp,hCm,fun t => ?_⟩
  have hPc : Continuous (fun y => P t ((e t).symm y)) := (hP t).comp (e t).symm.continuous
  rw [intervalIntegral.integral_add (hPc.intervalIntegrable _ _) intervalIntegrable_const,
    optical_real_chart_fastMean (e t) (J t) (hJ t) (he t) (hperiod t) (P t) (hP t) (hPper t),
    (hCD t).deriv]
  simp

/-- The leading connection at the physical scale (Md=Λ) has the stated
(d/κ) size whenever the centered chart derivative is bounded. -/
theorem norm_rescaled_slow_connection_le {M d Λ κ C : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) (hMd : M*d = Λ) {U : ℂ} (hU : ‖U‖ ≤ C) :
    ‖U / ((M*κ : ℝ) : ℂ)‖ ≤ C*(d/κ) := by
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hMInv : 1/M = d/Λ :=
    (div_eq_div_iff (ne_of_gt hM) (ne_of_gt hΛp)).mpr (by rw [mul_comm d M,hMd,one_mul])
  have hC : 0 ≤ C := (norm_nonneg U).trans hU
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hM hκ)]
  calc
    _ ≤ C/(M*κ) := div_le_div_of_nonneg_right hU (mul_pos hM hκ).le
    _ = (C/Λ)*(d/κ) := by
      calc
        _ = C*((1/M)/κ) := by ring
        _ = _ := by rw [hMInv]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (div_le_self hC hΛ) (div_nonneg ?_ hκ.le)
      by_contra! hd
      have hh := mul_neg_of_pos_of_neg hM hd
      rw [hMd] at hh
      linarith


end PeriodicAcoustic.Remark079
