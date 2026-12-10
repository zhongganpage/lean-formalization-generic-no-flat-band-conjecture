import PeriodicAcoustic.Class69PositiveTransverseResolvent

/-! Uniqueness of the strictly positive transverse Fourier resolvent. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

private theorem transversePotential_const (c : ℝ) (f : TransverseL2) :
    transversePotential (fun _ => c) continuous_const f = (c:ℂ) • f := by
  apply Lp.ext
  filter_upwards [transversePotential_ae (fun _ => c) continuous_const f,Lp.coeFn_smul (c:ℂ) f]
    with x h₁ h₂
  rw [h₁,h₂]
  rfl

/-- A homogeneous equation with a strictly positive scalar floor has
only the zero transverse value. -/
theorem eq_zero_of_positiveTransverseKineticResidual (β : TransversePhase)
    (U : TransverseCell → ℝ) (hU : Continuous U) (l c : ℝ) (hl : 0 < l)
    (hlo : ∀ x, l ≤ U x) (hhi : ∀ x, U x ≤ c) (u : TransverseL2)
    (h : ∀ n : TransverseFrequency,
      (freeTransverseKinetic β n:ℂ)*mFourierCoeff u n+
        mFourierCoeff (transversePotential U hU u) n = 0) :
    u = 0 := by
  let W := transversePotential U hU - transversePotential (fun _ => c) continuous_const
  have hc : 0 < c := hl.trans_le ((hlo 0).trans (hhi 0))
  let P := shiftedTransverseKineticInverse β c hc
  have hW : ‖W‖ ≤ c-l :=
    transversePotential_sub_norm_le U (fun _ => c) hU continuous_const
      (sub_nonneg.mpr ((hlo 0).trans (hhi 0))) (fun x => by
        rw [abs_of_nonpos (sub_nonpos.mpr (hhi x))]
        linarith only [hlo x])
  have hP : ‖P‖ ≤ c⁻¹ := hilbertDiagonal_opNorm_le _ _ _ _ _
  have hSmall : ‖P‖*‖W‖ < 1 := calc
    _ ≤ c⁻¹*(c-l) := mul_le_mul hP hW (norm_nonneg _) (inv_nonneg.mpr hc.le)
    _ < _ := by rw [inv_mul_eq_div]; exact (div_lt_one hc).mpr (sub_lt_self _ hl)
  have he : P (W u) = -u := by
    apply (mFourierBasis (d := Fin 2)).repr.injective
    apply lp.ext
    funext n
    simp only [mFourierBasis_repr]
    have hk : 0 ≤ freeTransverseKinetic β n := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcn : ((freeTransverseKinetic β n+c:ℝ):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos hk hc).ne'
    apply mul_left_cancel₀ hcn
    rw [shiftedTransverseKineticInverse_scaled_coeff]
    change mFourierCoeff (transversePotential U hU u -
      transversePotential (fun _ => c) continuous_const u) n =
      ((freeTransverseKinetic β n+c:ℝ):ℂ)*mFourierCoeff (-u) n
    rw [transversePotential_const]
    simp only [← mFourierBasis_repr,map_sub,map_smul,map_neg,lp.coeFn_sub,lp.coeFn_smul,
      lp.coeFn_neg,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Complex.ofReal_add]
    have hh := h n
    simp only [← mFourierBasis_repr] at hh
    linear_combination hh
  by_contra hu
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hle : ‖u‖ ≤ ‖P‖*‖W‖*‖u‖ := calc
    _ = ‖P (W u)‖ := by rw [he,norm_neg]
    _ ≤ ‖P‖*‖W u‖ := P.le_opNorm _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _)
  exact (not_lt_of_ge hle) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hSmall hp)

/-- The exact positive Fourier equation determines its value uniquely. -/
theorem positiveTransverseKineticResidual_unique (β : TransversePhase)
    (U : TransverseCell → ℝ) (hU : Continuous U) (l c : ℝ) (hl : 0 < l)
    (hlo : ∀ x, l ≤ U x) (hhi : ∀ x, U x ≤ c) (f u v : TransverseL2)
    (hu : ∀ n : TransverseFrequency,
      (freeTransverseKinetic β n:ℂ)*mFourierCoeff u n+
        mFourierCoeff (transversePotential U hU u) n = mFourierCoeff f n)
    (hv : ∀ n : TransverseFrequency,
      (freeTransverseKinetic β n:ℂ)*mFourierCoeff v n+
        mFourierCoeff (transversePotential U hU v) n = mFourierCoeff f n) :
    u = v := by
  apply sub_eq_zero.mp
  apply eq_zero_of_positiveTransverseKineticResidual β U hU l c hl hlo hhi
  intro n
  have h₁ := hu n
  have h₂ := hv n
  simp only [← mFourierBasis_repr,map_sub,lp.coeFn_sub,Pi.sub_apply] at h₁ h₂ ⊢
  linear_combination h₁-h₂

end PeriodicAcoustic.Class69

