import PeriodicAcoustic.Class30ContrastCriterion

/-! The exact spectral boundary sum of the antiperiodic first harmonic. -/

noncomputable section

namespace PeriodicAcoustic.Class30

def harmonicBoundarySpectralTerm (κ r : ℝ) (n : ℕ) : ℝ :=
  ((1-r^2)*r^(2*n)) / (2*Real.pi*κ*(1-r^2)*(2*(n : ℝ)+1))

private theorem harmonicBoundarySpectralTerm_eq (κ r : ℝ)
    (hκ : 0 < κ) (hr : |r| < 1) (n : ℕ) :
    harmonicBoundarySpectralTerm κ r n =
      (1/(2*Real.pi*κ))*(r^(2*n)/(2*(n : ℝ)+1)) := by
  have hpos : 0 < 1-r^2 := by
    have h₁ := (abs_lt.mp hr).1
    have h₂ := (abs_lt.mp hr).2
    nlinarith only [mul_pos (show 0 < 1-r by linarith) (show 0 < 1+r by linarith)]
  have hn : (2 : ℝ)*(n : ℝ)+1 ≠ 0 := by positivity
  unfold harmonicBoundarySpectralTerm
  field_simp [hκ.ne',Real.pi_ne_zero,hpos.ne',hn]

theorem harmonicBoundarySpectralSum_eq (κ r : ℝ) (hκ : 0 < κ) (hr : |r| < 1) :
    (∑' n : ℕ, harmonicBoundarySpectralTerm κ r n) =
      (1/(2*Real.pi*κ))*(if r = 0 then 1 else firstHarmonicAtanh r/r) := by
  simp_rw [harmonicBoundarySpectralTerm_eq κ r hκ hr]
  rw [tsum_mul_left]
  congr 1
  by_cases h₀ : r = 0
  · subst r
    simpa only [ite_true] using firstHarmonicBoundarySeries_zero
  · rw [ite_eq_right h₀]
    exact (hasSum_firstHarmonicBoundarySeries r hr h₀).tsum_eq

/-- Multiplying the spectral boundary entry by the exact crossing
strength produces the rank-one signed comparison constant. -/
theorem harmonicBoundarySpectralSum_times_crossing (κ r τ : ℝ)
    (hκ : 0 < κ) (hr : |r| < 1) :
    (Real.pi^2+τ^2)*κ*r*(∑' n : ℕ, harmonicBoundarySpectralTerm κ r n) =
      ((Real.pi^2+τ^2)/(2*Real.pi))*firstHarmonicAtanh r := by
  rw [harmonicBoundarySpectralSum_eq κ r hκ hr]
  by_cases h₀ : r = 0
  · simp [h₀,firstHarmonicAtanh]
  · rw [ite_eq_right h₀]
    field_simp [hκ.ne',Real.pi_ne_zero,h₀]

end PeriodicAcoustic.Class30
