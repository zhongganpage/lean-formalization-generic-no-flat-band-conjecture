import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smooth dependence of an interval integral on a finite-dimensional
parameter. Both the fixed and variable endpoints used for the fast
periodic primitive are available. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace PeriodicAcoustic.Class42

set_option maxHeartbeats 650000

section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

private def parameterDerivative (f : H × ℝ → ℝ) (x : H) (t : ℝ) : H →L[ℝ] ℝ :=
  (fderiv ℝ f (x,t)).comp (ContinuousLinearMap.inl ℝ H ℝ)

private theorem hasFDerivAt_parameterIntervalIntegral (f : H × ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (x : H) (a b : ℝ) :
    HasFDerivAt (fun y => ∫ t in a..b, f (y,t))
      (∫ t in a..b, parameterDerivative f x t) x := by
  have hDc : Continuous (Function.uncurry (parameterDerivative f)) :=
    (hf.fderiv_right (m := 0) (by norm_num)).continuous.clm_comp continuous_const
  have hD (t : ℝ) (y : H) :
      HasFDerivAt (fun z => f (z,t)) (parameterDerivative f y t) y := by
    have hpair : HasFDerivAt (fun z : H => (z,t)) (ContinuousLinearMap.inl ℝ H ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact (hf.differentiable_one (y,t)).hasFDerivAt.comp y hpair
  have hcompact : IsCompact (Metric.closedBall x 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨C,hC⟩ := (hcompact.image hDc.norm).bddAbove
  have hBound (p : H × ℝ) (hp : p ∈ Metric.closedBall x 1 ×ˢ uIcc a b) :
      ‖parameterDerivative f p.1 p.2‖ ≤ C := by
    apply hC
    exact ⟨p,hp,rfl⟩
  have hDiff : ∀ᵐ t ∂(volume.restrict (uIoc a b)), ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun z => f (z,t)) (parameterDerivative f y t) y :=
    Eventually.of_forall (fun t y _ => hD t y)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume) (F := fun y t => f (y,t)) (F' := parameterDerivative f)
    (a := a) (b := b) (s := Metric.ball x 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ (intervalIntegrable_const) hDiff
  · exact Eventually.of_forall fun y => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hDc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht y hy
    change ‖parameterDerivative f y t‖ ≤ C
    exact hBound (y,t) ⟨Metric.ball_subset_closedBall hy,uIoc_subset_uIcc ht⟩

/-- Smooth integration over a fixed real interval preserves every
available finite order of differentiability in the parameter. -/
theorem contDiff_parameterIntervalIntegral (n : ℕ) (f : H × ℝ → ℝ)
    (hf : ContDiff ℝ n f) (a b : ℝ) :
    ContDiff ℝ n (fun x => ∫ t in a..b, f (x,t)) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun y t => f (y,t)) hf.continuous a b
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    have h₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    let G (x : H) := ∫ t in a..b, f (x,t)
    have hder (x : H) : HasFDerivAt G (∫ t in a..b, parameterDerivative f x t) x :=
      hasFDerivAt_parameterIntervalIntegral f h₁ x a b
    refine ⟨fun x => (hder x).differentiableAt,by simp,fun h => ?_⟩
    let g (p : H × ℝ) := (fderiv ℝ f p) (h,0)
    have hg : ContDiff ℝ n g :=
      (hf.fderiv_right (m := n) (by simp)).clm_apply contDiff_const
    have he : (fun x => fderiv ℝ G x h) = fun x => ∫ t in a..b, g (x,t) := by
      funext x
      rw [(hder x).fderiv,ContinuousLinearMap.intervalIntegral_apply]
      · rfl
      · have hDc : Continuous (Function.uncurry (parameterDerivative f)) :=
          (h₁.fderiv_right (m := 0) (by norm_num)).continuous.clm_comp continuous_const
        exact (hDc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    change ContDiff ℝ n (fun x => fderiv ℝ G x h)
    rw [he]
    exact ih g hg

/-- Integrating up to a varying endpoint preserves smooth parameter
dependence. The change of variables uses the fixed unit interval. -/
theorem contDiff_parameterIntervalIntegral_to (f : H × ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y : H × ℝ => ∫ t in 0..y.2, f (y.1,t)) := by
  let g (p : (H × ℝ) × ℝ) := f (p.1.1,p.1.2*p.2)
  have hg : ContDiff ℝ ∞ g := hf.comp (by fun_prop)
  have hi : ContDiff ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, g (y,t)) :=
    contDiff_infty.mpr fun n => contDiff_parameterIntervalIntegral n g (contDiff_infty.mp hg n) 0 1
  have he : (fun y : H × ℝ => ∫ t in (0:ℝ)..y.2, f (y.1,t)) =
      fun y => y.2 * ∫ t in (0:ℝ)..1, g (y,t) := by
    funext ⟨x,b⟩
    change _ = b * ∫ t in (0:ℝ)..1, f (x,b*t)
    simpa only [mul_zero,mul_one,smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t : ℝ => f (x,t)) b).symm
  rw [he]
  exact contDiff_snd.mul hi

end

end PeriodicAcoustic.Class42
