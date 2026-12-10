import PeriodicAcoustic.Class59FreeBlockKinetic
import PeriodicAcoustic.Class59LineCompression

/-! Low transverse Fourier mass is controlled by the exact disk width times
the free kinetic residual. The statement works on each reflected pair. -/

noncomputable section

namespace PeriodicAcoustic.Class59

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem diskWidth_pos : 0 < diskWidth := by norm_num [diskWidth]

def lowTransverse (β : TransversePhase) (e : ℝ) (m : TransverseMode) : Prop :=
  ¬ highTransverse β e m

theorem diskWidth_le_abs_kineticResidual_of_low (β : TransversePhase) (e : ℝ)
    (m : TransverseMode) (hm : lowTransverse β e m) :
    (diskWidth : ℝ) ≤ |freeTransverseEnergy β m-e| := by
  have hd : freeTransverseEnergy β m < e-(diskWidth : ℝ) := lt_of_not_ge hm
  have ha := (neg_abs_le (freeTransverseEnergy β m-e))
  linarith only [hd,ha]

theorem transverseBlockRestriction_low_norm_le (β : TransversePhase) (e : ℝ)
    (u : TransverseBlockL2 V) (hu : transverseBlockFreeDomain β u) :
    ‖transverseBlockRestriction (lowTransverse β e) u‖ ≤
      ‖transverseBlockFreeApply β u hu-(e : ℂ) • u‖/(diskWidth : ℝ) := by
  classical
  let w := transverseBlockRestriction (lowTransverse β e) u
  let f := transverseBlockFreeApply β u hu-(e : ℂ) • u
  have hD : 0 < (diskWidth : ℝ) := by exact_mod_cast diskWidth_pos
  have hCoeff (m : TransverseMode) :
      (diskWidth : ℝ)*‖w m‖ ≤ ‖f m‖ := by
    by_cases hm : lowTransverse β e m
    · have hf : f m = ((freeTransverseEnergy β m-e : ℝ) : ℂ) • u m := by
        simp only [f,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
          transverseBlockFreeApply_coeff,Complex.ofReal_sub,sub_smul]
      rw [hf,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        show w m = u m from transverseBlockRestriction_of_mem _ _ hm]
      exact mul_le_mul_of_nonneg_right (diskWidth_le_abs_kineticResidual_of_low β e m hm) (norm_nonneg _)
    · rw [show w m = 0 from transverseBlockRestriction_of_not_mem _ _ hm,norm_zero,mul_zero]
      exact norm_nonneg _
  apply (le_div_iff₀ hD).mpr
  rw [mul_comm]
  apply (sq_le_sq₀ (mul_nonneg hD.le (norm_nonneg w)) (norm_nonneg f)).mp
  calc
    _ = ∑' m, (diskWidth : ℝ)^2*‖w m‖^2 := by
      rw [mul_pow,transverseBlock_norm_sq w,tsum_mul_left]
    _ ≤ ∑' m, ‖f m‖^2 := by
      apply ((transverseBlock_summable_sq w).mul_left _).tsum_le_tsum _ (transverseBlock_summable_sq f)
      intro m
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hD.le (norm_nonneg _)) (hCoeff m) 2
    _ = _ := (transverseBlock_norm_sq f).symm

end PeriodicAcoustic.Class59
