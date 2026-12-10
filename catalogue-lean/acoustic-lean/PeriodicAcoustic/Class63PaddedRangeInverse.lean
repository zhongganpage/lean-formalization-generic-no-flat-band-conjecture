import PeriodicAcoustic.Class47ProjectionRestriction
import PeriodicAcoustic.Class63ProjectionSectionLimit

/-! The inverse on the compressed Fourier range extends by the
identity on its complement, with a uniform operator bound. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class47

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def paddedRangeInverse (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (M : projectionRange P ≃L[ℂ] projectionRange P) : H →L[ℂ] H :=
  (projectionRange P).subtypeL.comp
    (M.symm.toContinuousLinearMap.comp (projectionOntoRange P hP)) + (1-P)

omit [CompleteSpace H] in
theorem paddedRangeInverse_apply (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (M : projectionRange P ≃L[ℂ] projectionRange P) (u : H) :
    paddedRangeInverse P hP M u =
      (M.symm (projectionOntoRange P hP u) : H)+(u-P u) := rfl

omit [CompleteSpace H] in
private theorem projectionOntoRange_apply_coe (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (u : H) : (projectionOntoRange P hP u : H) = P u := rfl

omit [CompleteSpace H] in
theorem norm_paddedRangeInverse_le (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (M : projectionRange P ≃L[ℂ] projectionRange P) (k : ℝ)
    (hNorm : ‖P‖ ≤ 1) (hM : ‖M.symm.toContinuousLinearMap‖ ≤ k) :
    ‖paddedRangeInverse P hP M‖ ≤ k+2 := by
  have hk := (norm_nonneg M.symm.toContinuousLinearMap).trans hM
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hPu : ‖P u‖ ≤ ‖u‖ :=
    (P.le_opNorm u).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hNorm (norm_nonneg u))
  have hMu : ‖(M.symm (projectionOntoRange P hP u) : H)‖ ≤ k*‖u‖ := by
    have h := (M.symm.toContinuousLinearMap.le_opNorm (projectionOntoRange P hP u)).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    change ‖(M.symm (projectionOntoRange P hP u) : H)‖ ≤ k*‖P u‖ at h
    exact h.trans (mul_le_mul_of_nonneg_left hPu hk)
  rw [paddedRangeInverse_apply]
  calc
    _ ≤ ‖(M.symm (projectionOntoRange P hP u) : H)‖+‖u-P u‖ := norm_add_le _ _
    _ ≤ k*‖u‖+(‖u‖+‖u‖) := add_le_add hMu ((norm_sub_le _ _).trans (add_le_add_right hPu _))
    _ = _ := by ring

omit [CompleteSpace H] in
theorem paddedRangeInverse_inverse (P A : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (M : projectionRange P ≃L[ℂ] projectionRange P)
    (hM : ∀ x : projectionRange P, (M x : H) = P (A (x : H))) :
    Function.LeftInverse (paddedRangeInverse P hP M) (paddedSection P A) ∧
      Function.RightInverse (paddedRangeInverse P hP M) (paddedSection P A) := by
  have hSection (u : H) : paddedSection P A u = P (A (P u))+(u-P u) := rfl
  have hProj (x : projectionRange P) : P (x : H) = x :=
    (mem_projectionRange_iff P x).mp x.property
  have hSplit (x y : H) (hx : P x = x) :
      P (x+(y-P y)) = x := by rw [map_add,map_sub,hx,hP,sub_self,add_zero]
  constructor
  · intro u
    have hProjected : projectionOntoRange P hP (paddedSection P A u) =
        M (projectionOntoRange P hP u) := by
      apply Subtype.ext
      rw [projectionOntoRange_apply_coe,hSection,hM,projectionOntoRange_apply_coe,hSplit _ _ (hP _)]
    rw [paddedRangeInverse_apply,hProjected,M.symm_apply_apply,hSection,projectionOntoRange_apply_coe,
      hSplit _ _ (hP _)]
    abel
  · intro u
    have hProjected : P (paddedRangeInverse P hP M u) =
        (M.symm (projectionOntoRange P hP u) : H) := by
      rw [paddedRangeInverse_apply,hSplit _ _ (hProj _)]
    rw [hSection,hProjected,← hM,M.apply_symm_apply,projectionOntoRange_apply_coe,paddedRangeInverse_apply]
    abel

/-- A finite inverse bound for the range gives a uniform padded inverse
and an explicit formula for its action on boundary forcing. -/
theorem exists_paddedSection_equiv_of_range_equiv
    (P A : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (M : projectionRange P ≃L[ℂ] projectionRange P) (k : ℝ)
    (hNorm : ‖P‖ ≤ 1) (hInv : ‖M.symm.toContinuousLinearMap‖ ≤ k)
    (hM : ∀ x : projectionRange P, (M x : H) = P (A (x : H))) :
    ∃ T : H ≃L[ℂ] H, T.toContinuousLinearMap = paddedSection P A ∧
      T.symm.toContinuousLinearMap = paddedRangeInverse P hP M ∧ ‖T.symm.toContinuousLinearMap‖ ≤ k+2 := by
  obtain ⟨hL,hR⟩ := paddedRangeInverse_inverse P A hP M hM
  let T := ContinuousLinearEquiv.ofBijective (paddedSection P A)
    (LinearMap.ker_eq_bot.mpr hL.injective) (LinearMap.range_eq_top.mpr hR.surjective)
  have hT : T.toContinuousLinearMap = paddedSection P A := rfl
  have hN : T.symm.toContinuousLinearMap = paddedRangeInverse P hP M := by
    apply ContinuousLinearMap.ext
    intro u
    have h := hL (T.symm u)
    change paddedRangeInverse P hP M (T (T.symm u)) = T.symm u at h
    rw [T.apply_symm_apply] at h
    exact h.symm
  exact ⟨T,hT,hN,hN ▸ norm_paddedRangeInverse_le P hP M k hNorm hInv⟩

end PeriodicAcoustic.Class63

