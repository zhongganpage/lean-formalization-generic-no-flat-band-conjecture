import PeriodicAcoustic.RegularizedKernelProjection
import PeriodicAcoustic.ResolventScalarMeasure

/-! The mass at zero of a scalar spectral measure is the squared norm
of the kernel projection. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def kernelTest (n : ℕ) (x : ℝ) := (1 + (n+1 : ℕ) * x^2)⁻¹

private theorem kernelTest_continuous (n : ℕ) : Continuous (kernelTest n) := by
  unfold kernelTest
  exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).inv₀
    (fun x => (by positivity : 0 < (1 : ℝ) + (n+1 : ℕ) * x^2).ne')

private theorem cfc_kernelTest (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (n : ℕ) :
    cfc (kernelTest n) T = regularizedKernel T n := by
  let g (x : ℝ) := 1 + (n+1 : ℕ) * x^2
  have hg : Continuous g := continuous_const.add (continuous_const.mul (continuous_id.pow 2))
  have hprod : cfc (fun x => g x * kernelTest n x) T = (1 : H →L[ℂ] H) := by
    have he : (fun x => g x * kernelTest n x) = (fun _ : ℝ => (1 : ℝ)) :=
      funext fun x => mul_inv_cancel₀ (by dsimp [g]; positivity)
    rw [he,cfc_const 1 T hT,map_one]
  rw [cfc_mul g (kernelTest n) T hg.continuousOn (kernelTest_continuous n).continuousOn] at hprod
  have he : cfc g T = kernelPenalty T n := by
    unfold g
    rw [cfc_const_add 1 (fun x : ℝ => (n+1 : ℕ)*x^2) T
      (continuous_const.mul (continuous_id.pow 2)).continuousOn hT,
      cfc_const_mul ((n+1 : ℕ) : ℝ) (fun x : ℝ => x^2) T (continuous_id.pow 2).continuousOn,
      cfc_pow_id T 2 hT, map_one]
    rw [kernelPenalty, show T.adjoint = T from hT, pow_two]
    rfl
  rw [he] at hprod
  ext v
  apply ((kernelPenalty_coercive T n).equiv zero_lt_one).injective
  change kernelPenalty T n (cfc (kernelTest n) T v) = kernelPenalty T n (regularizedKernel T n v)
  rw [kernelPenalty_regularizedKernel]
  exact congrArg (fun R : H →L[ℂ] H => R v) hprod

theorem scalarSpectralMeasure_zero_real (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    (scalarSpectralMeasure T hT v).real {0} = (inner ℂ v (kernelProjection T v)).re := by
  let μ := scalarSpectralMeasure T hT v
  let G := ({0} : Set ℝ).indicator (fun _ => (1 : ℝ))
  have hpoint (x : ℝ) : Tendsto (fun n => kernelTest n x) atTop (𝓝 (G x)) := by
    by_cases hx : x = 0
    · subst x; simp [kernelTest,G]
    have hf : Tendsto (fun n : ℕ => (1:ℝ)+(n+1:ℕ)*x^2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (sq_pos_of_ne_zero hx))
    simpa [G,hx,kernelTest,Function.comp_def] using tendsto_inv_atTop_zero.comp hf
  have hdom : Tendsto (fun n => ∫ x, kernelTest n x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => 1)
    · exact fun n => (kernelTest_continuous n).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun x => by
        have h : (1:ℝ) ≤ 1 + (n+1 : ℕ)*x^2 := le_add_of_nonneg_right (by positivity)
        rw [Real.norm_eq_abs,abs_of_nonneg (by unfold kernelTest; positivity)]
        exact inv_le_one_of_one_le₀ h
    · exact Eventually.of_forall hpoint
  have hG : (∫ x, G x ∂μ) = μ.real {0} := by
    change (∫ x, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x ∂μ) = _
    rw [integral_indicator (measurableSet_singleton 0),integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  have hop : Tendsto (fun n => ∫ x, kernelTest n x ∂μ) atTop
      (𝓝 ((inner ℂ v (kernelProjection T v)).re)) := by
    simp_rw [μ,integral_scalarSpectralMeasure T hT v _ (kernelTest_continuous _),cfc_kernelTest T hT]
    exact Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner (tendsto_regularizedKernel T v))
  exact hG ▸ tendsto_nhds_unique hdom hop

theorem scalarSpectralMeasure_zero_of_injective (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H)
    (hi : Function.Injective T) : scalarSpectralMeasure T hT v {0} = 0 := by
  have h := kernelProjection_mem T v
  have hk : kernelProjection T v = 0 := hi (h.trans T.map_zero.symm)
  have hz := scalarSpectralMeasure_zero_real T hT v
  rw [hk,inner_zero_right,Complex.zero_re] at hz
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz

end PeriodicAcoustic
