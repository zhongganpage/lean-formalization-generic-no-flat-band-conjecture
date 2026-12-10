import PeriodicAcoustic.Class63FiniteUniformGain
import PeriodicAcoustic.Class63PreconditionedSection

/-! The positive trial bound supplies the actual finite inverse and
the same norm estimate for every compressed section. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

theorem exists_finiteSectionEquiv_of_norm_floor (A : H →L[ℂ] H) (δ : ℝ) (hδ : 0 < δ)
    (hFloor : ∀ x, δ*‖x‖ ≤ ‖A x‖) :
    ∃ M : H ≃L[ℂ] H, M.toContinuousLinearMap = A ∧
      ‖M.symm.toContinuousLinearMap‖ ≤ δ⁻¹ := by
  have hInj : Function.Injective A := (injective_iff_map_eq_zero A).mpr fun x hx => by
    have h := hFloor x
    rw [hx,norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hδ) (norm_nonneg _))
  have hSurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hInj
  let M := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  refine ⟨M,rfl,ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le) fun y => ?_⟩
  have h := hFloor (M.symm y)
  change δ*‖M.symm y‖ ≤ ‖M (M.symm y)‖ at h
  rw [M.apply_symm_apply] at h
  change ‖M.symm y‖ ≤ δ⁻¹*‖y‖
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hδ).mpr
  simpa only [mul_comm] using h

end PeriodicAcoustic.Class63
