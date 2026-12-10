import PeriodicAcoustic.Class71WeightedSignThreshold

/-! The explicit graph threshold is monotone under common leading,
residual, and scale bounds. -/

noncomputable section

namespace PeriodicAcoustic.Class71

theorem opticalEnergyThreshold_sq_le
    (L T C₀ C₁ Lmax C₀max C₁max δ : ℝ)
    (hL : 0 ≤ L) (hLmax : L ≤ Lmax)
    (h₀ : C₀ ≤ C₀max) (h₁ : 0 ≤ C₁) (h₁max : C₁ ≤ C₁max)
    (hδ : 0 < δ) (hGap : δ ≤ T-L) :
    ((L*Real.sqrt C₀+C₁+1)/(T-L))^2 ≤
      ((Lmax*Real.sqrt C₀max+C₁max+1)/δ)^2 := by
  have hT : 0 < T-L := hδ.trans_le hGap
  have hLp : 0 ≤ Lmax := hL.trans hLmax
  have h₁p : 0 ≤ C₁max := h₁.trans h₁max
  have hN : 0 ≤ L*Real.sqrt C₀+C₁+1 := by positivity
  have hP : 0 ≤ Lmax*Real.sqrt C₀max+C₁max+1 := by positivity
  have hNum : L*Real.sqrt C₀+C₁+1 ≤ Lmax*Real.sqrt C₀max+C₁max+1 :=
    add_le_add (add_le_add
      (mul_le_mul hLmax (Real.sqrt_le_sqrt h₀) (Real.sqrt_nonneg _) hLp) h₁max) le_rfl
  apply (sq_le_sq₀ (div_nonneg hN hT.le) (div_nonneg hP hδ.le)).2
  exact (div_le_div_of_nonneg_right hNum hT.le).trans (div_le_div_of_nonneg_left hP hδ hGap)

theorem opticalScaleEnergyThreshold_sq_le
    (d dmax K γ Cdiv CW Ca Cp : ℝ) (hd : 0 ≤ d) (hD : d ≤ dmax)
    (hK : 0 ≤ K) (hGap : dmax*K < 2*Real.pi*Real.sqrt γ)
    (hCdiv : 0 ≤ Cdiv) (hCa : 0 ≤ Ca) (hCp : 0 ≤ Cp) :
    ((d*K*Real.sqrt (d^2*Cdiv/2+CW)+(Ca+Cp)+1)/(2*Real.pi*Real.sqrt γ-d*K))^2 ≤
      ((dmax*K*Real.sqrt (dmax^2*Cdiv/2+CW)+(Ca+Cp)+1)/(2*Real.pi*Real.sqrt γ-dmax*K))^2 := by
  have hMul := mul_le_mul_of_nonneg_right hD hK
  have hSq := pow_le_pow_left₀ hd hD 2
  have h₀ : d^2*Cdiv/2+CW ≤ dmax^2*Cdiv/2+CW :=
    add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSq hCdiv) (by norm_num)) le_rfl
  exact opticalEnergyThreshold_sq_le _ _ _ _ _ _ _ _ (mul_nonneg hd hK) hMul h₀
    (add_nonneg hCa hCp) le_rfl (sub_pos.mpr hGap) (sub_le_sub_left hMul _)

end PeriodicAcoustic.Class71

