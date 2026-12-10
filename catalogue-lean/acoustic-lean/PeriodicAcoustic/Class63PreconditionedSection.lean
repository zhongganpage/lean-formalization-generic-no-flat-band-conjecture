import PeriodicAcoustic.Class63StrongInverseLimit

/-! A uniform value-norm gap for the finite off-diagonal block
controls its inverse in the diagonal graph norm. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If (J^{-1}) measures the diagonal graph norm, the inverse of the
preconditioned finite section has a bound independent of the largest
retained diagonal entry. -/
theorem norm_preconditionedSection_inverse_le
    (M J : H ≃L[ℂ] H) (D V : H →L[ℂ] H) (δ K : ℝ) (hδ : 0 < δ)
    (hM : M.toContinuousLinearMap = D+V) (hV : ‖V‖ ≤ K)
    (hGap : ∀ x, δ*‖x‖ ≤ ‖M x‖)
    (hGraph : ∀ x, ‖J.symm x‖ ≤ ‖x‖+‖D x‖) :
    ‖J.symm.toContinuousLinearMap.comp M.symm.toContinuousLinearMap‖ ≤ 1+(1+K)/δ := by
  have hK : 0 ≤ K := (norm_nonneg V).trans hV
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let x := M.symm u
  have hx : M x = u := M.apply_symm_apply u
  have hux : ‖x‖ ≤ ‖u‖/δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm,← hx]
    exact hGap x
  have hD : D x = u-V x := by
    have h := congrArg (fun T : H →L[ℂ] H => T x) hM
    change M x = D x+V x at h
    rw [hx] at h
    exact eq_sub_of_add_eq h.symm
  have hDx : ‖D x‖ ≤ ‖u‖+K*‖x‖ := by
    rw [hD]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl ‖u‖)
      ((V.le_opNorm x).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg x))))
  change ‖J.symm x‖ ≤ _
  calc
    _ ≤ ‖x‖+‖D x‖ := hGraph x
    _ ≤ ‖x‖+(‖u‖+K*‖x‖) := add_le_add (le_refl _) hDx
    _ = ‖u‖+(1+K)*‖x‖ := by ring
    _ ≤ ‖u‖+(1+K)*(‖u‖/δ) := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hux (by positivity))
    _ = _ := by ring

end PeriodicAcoustic.Class63
