import PeriodicAcoustic.Class65JacobiDiagonals

/-! The scalar completed-square estimate for the retained Class 65 paired
row norms. The two removed opposite-sign edges are handled separately. -/

namespace PeriodicAcoustic.Class65

private theorem young_scaled (c u v : ℝ) {a : ℝ} (ha : 0 < a) :
    2*c*u*v ≤ a*v^2+c^2/a*u^2 := by
  apply (mul_le_mul_iff_right₀ ha).mp
  have hmul : a*(a*v^2+c^2/a*u^2) = a^2*v^2+c^2*u^2 := by
    field_simp [ha.ne']
  rw [hmul]
  nlinarith only [sq_nonneg (a*v-c*u)]

namespace DetuningRegime

theorem diagonal_pos (p : DetuningRegime) (i : Fin 5) : 0 < p.diagonal i := by
  have h : 0 < p.diagonalMilli i := by cases p <;> fin_cases i <;> decide +kernel
  unfold diagonal
  positivity

/-- The retained same-sign interactions leave exactly the advertised
diagonal weight on all five reflected axial pairs. -/
theorem diagonal_le_trace_quadratic (p : DetuningRegime)
    (z₀ z₁ z₂ z₃ z₄ : ℝ) {D₃ D₄ : ℝ}
    (h₃ : (p.traceThreeMilli : ℝ)/1000 ≤ D₃) (h₄ : (p.traceFourMilli : ℝ)/1000 ≤ D₄) :
    p.diagonal 0*z₀^2+p.diagonal 1*z₁^2+p.diagonal 2*z₂^2+
        p.diagonal 3*z₃^2+p.diagonal 4*z₄^2 ≤
      z₀^2+3*z₁^2+5*z₂^2+D₃*z₃^2+D₄*z₄^2-
        2*((147/100)*z₀*z₂+(245/100)*z₁*z₃+(343/100)*z₂*z₄) := by
  let d₃ := (p.traceThreeMilli : ℝ)/1000-p.diagonal 3
  let d₄ := (p.traceFourMilli : ℝ)/1000-p.diagonal 4
  obtain ⟨h₀, hp₃, hp₄, hp₁, hp₂⟩ := p.diagonal_schur_bounds
  have hy₀ := young_scaled (147/100) z₂ z₀ (a := 85/100) (by norm_num)
  have hy₃ := young_scaled (245/100) z₁ z₃ (a := d₃) hp₃
  have hy₄ := young_scaled (343/100) z₂ z₄ (a := d₄) hp₄
  have hg₁ := mul_le_mul_of_nonneg_right hp₁.le (sq_nonneg z₁)
  have hg₂ := mul_le_mul_of_nonneg_right hp₂.le (sq_nonneg z₂)
  have hd₃ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg z₃)
  have hd₄ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg z₄)
  dsimp [d₃,d₄] at hy₃ hy₄
  rw [h₀]
  nlinarith only [hy₀,hy₃,hy₄,hg₁,hg₂,hd₃,hd₄]

end DetuningRegime
end PeriodicAcoustic.Class65
