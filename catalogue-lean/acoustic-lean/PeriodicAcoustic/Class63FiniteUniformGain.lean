import PeriodicAcoustic.Class63FiniteGainFromPositive

/-! A uniform positive trial gap gives a uniform strict margin in
the finite return gain, which can be passed through a strong limit. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

def strictGainFactor (δ b : ℝ) : ℝ := 2 / Real.sqrt (1+2*δ/b^2)

theorem strictGainFactor_pos_lt_two {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) :
    0 < strictGainFactor δ b ∧ strictGainFactor δ b < 2 := by
  have hRatio : 0 < 2*δ/b^2 := by positivity
  have hS : 1 < Real.sqrt (1+2*δ/b^2) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith
  exact ⟨div_pos (by norm_num) (lt_trans zero_lt_one hS),
    (div_lt_iff₀ (lt_trans zero_lt_one hS)).mpr (by linarith)⟩

theorem norm_centeredReturnGain_le_strictGainFactor
    (M : X ≃L[ℂ] X) (L : Y →L[ℂ] X) (R : X →L[ℂ] Y)
    (P : Submodule ℂ (X × X)) (δ b : ℝ) (hδ : 0 < δ) (hb : 0 < b)
    (hR : ‖R‖ ≤ b) (hDim : Module.finrank ℂ P = Module.finrank ℂ X)
    (hPositive : ∀ u : P, δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 (M u.val.1)).re -
        (1/2 : ℝ)*(‖R u.val.1‖^2+‖L.adjoint u.val.2‖^2)) :
    ‖centeredReturnGain M L R‖ ≤ strictGainFactor δ b := by
  have hPos' (u : P) : δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 (M.toContinuousLinearMap u.val.1)).re :=
    (hPositive u).trans (sub_le_self _ (by positivity))
  have hSurj := first_projection_surjective_of_positiveLiftSubspace
    M.toContinuousLinearMap P δ hδ hDim hPos'
  apply ContinuousLinearMap.opNorm_le_bound _ (strictGainFactor_pos_lt_two hδ hb).1.le
  intro v
  obtain ⟨u,hu⟩ := hSurj (M.symm (L v))
  change u.val.1 = M.symm (L v) at hu
  let w := L.adjoint u.val.2
  let t := ‖R u.val.1‖
  have h := hPositive u
  rw [hu,M.apply_symm_apply,← ContinuousLinearMap.adjoint_inner_left,← hu] at h
  change δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
    2*(inner ℂ w v).re - (1/2 : ℝ)*(t^2+‖w‖^2) at h
  have hInner : (inner ℂ w v).re ≤ ‖w‖*‖v‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have hSquare : 2*δ*‖u.val.1‖^2+t^2 ≤ 4*‖v‖^2 := by
    nlinarith only [h,hInner,sq_nonneg (‖w‖-2*‖v‖), mul_nonneg hδ.le (sq_nonneg ‖u.val.2‖)]
  have ht : t ≤ b*‖u.val.1‖ :=
    (R.le_opNorm u.val.1).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have ht' : t/b ≤ ‖u.val.1‖ := (div_le_iff₀ hb).mpr (by simpa only [mul_comm] using ht)
  have hsquare := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hb.le) ht' 2
  have hCombined : (1+2*δ/b^2)*t^2 ≤ 4*‖v‖^2 := by
    have h' := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 2*δ by positivity)
    rw [div_pow] at h'
    calc
      _ = 2*δ*(t^2/b^2)+t^2 := by ring
      _ ≤ _ := (add_le_add h' (le_refl (t^2))).trans hSquare
  have hS : 0 < Real.sqrt (1+2*δ/b^2) := Real.sqrt_pos.2 (by positivity)
  have hBound : (Real.sqrt (1+2*δ/b^2)*t)^2 ≤ (2*‖v‖)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+2*δ/b^2)]
    nlinarith only [hCombined]
  have hFinal : Real.sqrt (1+2*δ/b^2)*t ≤ 2*‖v‖ := by
    by_contra! hgt
    have hsum : 0 < Real.sqrt (1+2*δ/b^2)*t + 2*‖v‖ := by
      linarith only [hgt,show 0 ≤ 2*‖v‖ by positivity]
    have hd := mul_pos (sub_pos.mpr hgt) hsum
    nlinarith only [hd,hBound]
  change ‖R (M.symm (L v))‖ ≤ 2/Real.sqrt (1+2*δ/b^2)*‖v‖
  rw [← hu]
  change t ≤ 2/Real.sqrt (1+2*δ/b^2)*‖v‖
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hS).mpr
  simpa only [mul_comm] using hFinal

end PeriodicAcoustic.Class63

