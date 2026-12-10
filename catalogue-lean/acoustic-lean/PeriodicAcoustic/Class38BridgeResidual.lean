import PeriodicAcoustic.Class43ShellAbsorption

/-! The squared comparison estimates the forced physical residual
after adding a bounded bridge to the reference form. -/

noncomputable section

namespace PeriodicAcoustic.Class38

section ValueSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A weak solution represented by the reference inverse obeys the
quantitative inverse bound from the squared comparison. -/
theorem norm_le_of_bridge_sandwich_residual (R K : H →L[ℂ] H)
    {ρ : ℝ} (hR : ‖R‖ ≤ ρ) (hSand : ‖R*K*R‖ ≤ ρ)
    (hsmall : ‖R*K*R‖*‖K‖ ≤ 1/2) (x f : H)
    (he : x+R (K x) = R f) : ‖x‖ ≤ 4*ρ*‖f‖ := by
  let L := R*K*R
  have hstep := congrArg (fun v => R (K v)) he
  change R (K (x+R (K x))) = L f at hstep
  rw [map_add,map_add] at hstep
  change R (K x)+L (K x) = L f at hstep
  have hforcing : x = R f - L f + L (K x) := by
    calc
      _ = (x+R (K x))-R (K x) := (add_sub_cancel_right x _).symm
      _ = R f - (R (K x)+L (K x)) + L (K x) := by rw [he]; abel
      _ = _ := by rw [hstep]
  have h₁ : ‖R f‖ ≤ ρ*‖f‖ := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have h₂ : ‖L f‖ ≤ ρ*‖f‖ := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hSand (norm_nonneg _))
  have h₃ : ‖L (K x)‖ ≤ (1/2)*‖x‖ := by
    calc
      _ ≤ ‖L‖*‖K x‖ := L.le_opNorm _
      _ ≤ ‖L‖*(‖K‖*‖x‖) := mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
      _ = (‖L‖*‖K‖)*‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hnorm : ‖x‖ ≤ ρ*‖f‖+ρ*‖f‖+(1/2)*‖x‖ := by
    conv_lhs => rw [hforcing]
    calc
      _ ≤ ‖R f-L f‖+‖L (K x)‖ := norm_add_le _ _
      _ ≤ (‖R f‖+‖L f‖)+‖L (K x)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
  linarith only [hnorm]

/-- A sufficiently small compressed bridge and two complementary row tails
give a forced inverse estimate. The shell width and the compression budget
can be fixed independently of the phases and fields. -/
theorem exists_shell_width_and_compression_for_bridge_residual {ρ B H₀ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hH : 0 ≤ H₀) :
    ∃ L > 0, ∃ σ > 0, ∀ (R K P χ : H →L[ℂ] H),
      ‖R‖ ≤ ρ → ‖K‖ ≤ B → ‖P‖ ≤ 1 → ‖χ‖ ≤ 1 →
      P.comp (K.comp P) = K → ‖χ.comp (K.comp χ)‖ ≤ σ →
      ‖(R.comp P).comp (1-χ)‖ ≤ H₀/L → ‖(1-χ).comp (P.comp R)‖ ≤ H₀/L →
      ∀ x f, x+R (K x) = R f → ‖x‖ ≤ 4*ρ*‖f‖ := by
  let d := min ρ (1/(2*(B+1)))
  have hd : 0 < d := lt_min hρ (by positivity)
  let σ := d/(2*ρ^2)
  have hσ : 0 < σ := div_pos hd (by positivity)
  let L := 1+(4*ρ*B*H₀)/d
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLd : 2*ρ*B*H₀/L ≤ d/2 := by
    apply (div_le_iff₀ hL).mpr
    dsimp only [L]
    have h : d/2*((4*ρ*B*H₀)/d) = 2*ρ*B*H₀ := by field_simp [hd.ne']; ring
    rw [mul_add,mul_one,h]
    exact le_add_of_nonneg_left (by positivity)
  have hσd : ρ^2*σ = d/2 := by
    dsimp only [σ]
    field_simp [hρ.ne']
  have hdB : d*B ≤ 1/2 := by
    calc
      _ ≤ (1/(2*(B+1)))*B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB
      _ ≤ (1/(2*(B+1)))*(B+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp [show B+1 ≠ 0 by positivity]
  refine ⟨L,hL,σ,hσ,fun R K P χ hR hK hP hχ hPK hχK hleft hright x f hf => ?_⟩
  have hSand := PeriodicAcoustic.Class43.shell_sandwich_norm_le R P P K χ hP hP hχ hleft hright hχK
  rw [hPK] at hSand
  have hb : ‖R*K*R‖ ≤ d := by
    change ‖(R.comp K).comp R‖ ≤ d
    refine hSand.trans ?_
    calc
      _ ≤ ρ^2*σ + ρ*B*(H₀/L+H₀/L) := add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg R) hR 2) hσ.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul hR hK (norm_nonneg K) hρ.le) (by positivity))
      _ = d/2+2*ρ*B*H₀/L := by rw [hσd]; ring
      _ ≤ d/2+d/2 := add_le_add le_rfl hLd
      _ = d := by ring
  exact norm_le_of_bridge_sandwich_residual R K hR (hb.trans (min_le_left _ _))
    ((mul_le_mul hb hK (norm_nonneg _) hd.le).trans hdB) x f hf

/-- Exact clearance of the compressed bridge is a special case. -/
theorem exists_shell_width_for_bridge_residual {ρ B H₀ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hH : 0 ≤ H₀) :
    ∃ L > 0, ∀ (R K P χ : H →L[ℂ] H),
      ‖R‖ ≤ ρ → ‖K‖ ≤ B → ‖P‖ ≤ 1 → ‖χ‖ ≤ 1 →
      P.comp (K.comp P) = K → χ.comp (K.comp χ) = 0 →
      ‖(R.comp P).comp (1-χ)‖ ≤ H₀/L → ‖(1-χ).comp (P.comp R)‖ ≤ H₀/L →
      ∀ x f, x+R (K x) = R f → ‖x‖ ≤ 4*ρ*‖f‖ := by
  obtain ⟨L,hL,σ,hσ,h⟩ := exists_shell_width_and_compression_for_bridge_residual (H := H) hρ hB hH
  refine ⟨L,hL,fun R K P χ hR hK hP hχ hPK hχK => h R K P χ hR hK hP hχ hPK ?_⟩
  rw [hχK,norm_zero]
  exact hσ.le

end ValueSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complementary trace estimate at the adjoint reference controls
the left tail at the original reference. -/
theorem leftTraceTail_le_of_adjoint (R R' P χ : H →L[ℂ] H)
    (hR : R.adjoint = R') (hP : P.adjoint = P) (hχ : χ.adjoint = χ) {d : ℝ}
    (h : ‖(1-χ).comp (P.comp R')‖ ≤ d) : ‖(R.comp P).comp (1-χ)‖ ≤ d := by
  have he : ((R.comp P).comp (1-χ)).adjoint = (1-χ).comp (P.comp R') := by
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,map_sub,
      ContinuousLinearMap.adjoint_one,hχ,hP,hR]
  calc
    _ = ‖((R.comp P).comp (1-χ)).adjoint‖ := (ContinuousLinearMap.adjoint.norm_map _).symm
    _ = _ := congrArg norm he
    _ ≤ d := h

end HilbertSpace

end PeriodicAcoustic.Class38
