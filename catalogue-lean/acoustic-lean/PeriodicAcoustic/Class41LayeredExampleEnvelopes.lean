import PeriodicAcoustic.Class41LayeredExample

namespace PeriodicAcoustic.Class41

/-- The cosine envelope of the literal winding term cannot be a constant
multiple of the positive layered transverse coefficient. -/
theorem layeredExample_cosineEnvelope_nonproportional :
    ¬ ∃ c : ℝ, ∀ z : ℝ, Real.cos (2 * Real.pi * z) = c * (2 + Real.cos (2 * Real.pi * z)) := by
  rintro ⟨c, h⟩
  have hquarter := h (1/4)
  rw [show 2 * Real.pi * (1/4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at hquarter
  have hzero := h 0
  norm_num at hzero
  linarith only [hquarter, hzero]

end PeriodicAcoustic.Class41
