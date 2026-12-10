import PeriodicAcoustic.Class63LiftGainSingularVector

/-! A lower bound for the full lift turns the limiting weak gain bound
into the strict bound required by the disk test. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private theorem return_defect_norm_sq (G : Y →L[ℂ] Y) (hG : ‖G‖ ≤ 2) (v : Y) :
    ‖v-(1/4:ℂ) • G.adjoint (G v)‖^2 ≤ ‖v‖^2-(1/4:ℝ)*‖G v‖^2 := by
  have hA : ‖G.adjoint (G v)‖ ≤ 2*‖G v‖ := by
    apply (G.adjoint.le_opNorm (G v)).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hG (norm_nonneg _)
  have hAsq := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hN : ‖(1/4:ℂ) • G.adjoint (G v)‖^2 ≤ (1/4:ℝ)*‖G v‖^2 := by
    rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ))]
    nlinarith only [hAsq]
  have hInner : (inner ℂ v ((1/4:ℂ) • G.adjoint (G v))).re = (1/4:ℝ)*‖G v‖^2 := by
    rw [inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
      show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg ((1/4:ℝ)*·) (norm_sq_eq_re_inner (𝕜 := ℂ) (G v)).symm
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,hInner]
  linarith only [hN]

private theorem centeredLift_gain_residual (M : X ≃L[ℂ] X) (L : Y →L[ℂ] X) (R : X →L[ℂ] Y) (v : Y) :
    let G := centeredReturnGain M L R
    let x := M.symm (L v)
    let y := -((1/2:ℂ) • M.symm.toContinuousLinearMap.adjoint (R.adjoint (G v)))
    M.toContinuousLinearMap.adjoint y+(1/2:ℂ) • R.adjoint (R x) = 0 ∧
      M x+(1/2:ℂ) • L (L.adjoint y) = L (v-(1/4:ℂ) • G.adjoint (G v)) := by
  let G := centeredReturnGain M L R
  let x := M.symm (L v)
  let y := -((1/2:ℂ) • M.symm.toContinuousLinearMap.adjoint (R.adjoint (G v)))
  have hInv : M.symm.toContinuousLinearMap.comp M.toContinuousLinearMap = 1 := by
    ext u : 1
    exact M.symm_apply_apply u
  have hM (u : X) : M.toContinuousLinearMap.adjoint (M.symm.toContinuousLinearMap.adjoint u) = u := by
    have h := congrArg (fun T : X →L[ℂ] X => T.adjoint u) hInv
    simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_one,one_apply_eq_self] using h
  have hRx : R x = G v := rfl
  change M.toContinuousLinearMap.adjoint y+(1/2:ℂ) • R.adjoint (R x) = 0 ∧
    M x+(1/2:ℂ) • L (L.adjoint y) = L (v-(1/4:ℂ) • G.adjoint (G v))
  constructor
  · rw [hRx]
    simp [y,map_neg,map_smul,hM]
  · have hGadj : L.adjoint (M.symm.toContinuousLinearMap.adjoint (R.adjoint (G v))) = G.adjoint (G v) := by
      simp only [G,centeredReturnGain,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]
    change M (M.symm (L v))+(1/2:ℂ) • L (L.adjoint y) = _
    simp only [M.apply_symm_apply,y,map_neg,map_smul,hGadj,smul_neg,smul_smul,sub_eq_add_neg,map_add]
    rw [show (1/2:ℂ)*(1/2:ℂ) = 1/4 by norm_num]

/-- Uniform invertibility of the full lift and a limiting closed gain
bound force the strict return inequality. -/
theorem centeredReturnGain_lt_two_of_lift_lower
    (M : X ≃L[ℂ] X) (L : Y →L[ℂ] X) (R : X →L[ℂ] Y)
    (hWeak : ‖centeredReturnGain M L R‖ ≤ (2:ℝ))
    {γ : ℝ} (hγ : 0 < γ)
    (hLift : ∀ x y, γ*‖x‖ ≤ ‖M.toContinuousLinearMap.adjoint y+(1/2:ℂ) • R.adjoint (R x)‖+
      ‖M x+(1/2:ℂ) • L (L.adjoint y)‖) :
    ‖centeredReturnGain M L R‖ < (2:ℝ) := by
  let G := centeredReturnGain M L R
  let K := ‖R‖*‖L‖
  let b := γ^2+K^2/4
  have hK : 0 ≤ K := by positivity
  have hb : 0 < b := by positivity
  let cap := Real.sqrt (K^2/b)
  have hcap : 0 ≤ cap := Real.sqrt_nonneg _
  have hCapSq : cap^2 = K^2/b := Real.sq_sqrt (by positivity)
  have hCap : cap < 2 := by
    apply (sq_lt_sq₀ hcap (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [hCapSq]
    apply (div_lt_iff₀ hb).mpr
    dsimp [b]
    nlinarith only [sq_pos_of_pos hγ]
  refine (ContinuousLinearMap.opNorm_le_bound G hcap ?_).trans_lt hCap
  intro v
  let x := M.symm (L v)
  let y := -((1/2:ℂ) • M.symm.toContinuousLinearMap.adjoint (R.adjoint (G v)))
  let d := v-(1/4:ℂ) • G.adjoint (G v)
  have hRes := centeredLift_gain_residual M L R v
  change M.toContinuousLinearMap.adjoint y+(1/2:ℂ) • R.adjoint (R x) = 0 ∧
    M x+(1/2:ℂ) • L (L.adjoint y) = L d at hRes
  have h := hLift x y
  rw [hRes.1,hRes.2,norm_zero,zero_add] at h
  have hX : γ*‖x‖ ≤ ‖L‖*‖d‖ := h.trans (L.le_opNorm d)
  have hRx : ‖G v‖ ≤ ‖R‖*‖x‖ := R.le_opNorm x
  have hG : γ*‖G v‖ ≤ K*‖d‖ := by
    have h₁ := mul_le_mul_of_nonneg_left hRx hγ.le
    have h₂ := mul_le_mul_of_nonneg_left hX (norm_nonneg R)
    dsimp [K]
    nlinarith only [h₁,h₂]
  have hSq := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) hG 2
  have hD : ‖d‖^2 ≤ ‖v‖^2-(1/4:ℝ)*‖G v‖^2 := return_defect_norm_sq G hWeak v
  have hDSq := mul_le_mul_of_nonneg_left hD (sq_nonneg K)
  have hFin : b*‖G v‖^2 ≤ K^2*‖v‖^2 := by
    dsimp [b]
    rw [mul_pow,mul_pow] at hSq
    nlinarith only [hSq,hDSq]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcap (norm_nonneg _))).mp
  rw [mul_pow,hCapSq,div_mul_eq_mul_div]
  exact (le_div_iff₀ hb).mpr (by rwa [mul_comm (‖G v‖^2) b])

end PeriodicAcoustic.Class63
