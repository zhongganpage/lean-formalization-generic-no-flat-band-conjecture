import PeriodicAcoustic.Class61EndpointReplay
import PeriodicAcoustic.Class52ExactRationalGrid

/-! The scaled Class 61 initial entries lie on the (2^{-72})
grid exactly. Interval widths enter only in elimination. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class61

open Class52 Class52.SparseReplay IntervalReplay

private theorem shiftedDiagonal_eq_eighth (r : WideWindowRow) (i : Index) (e : ℕ) :
    ∃ z : ℤ, 50 * (rationalStencilDiagonal r.gamma1 r.gamma2 i - (e : ℚ) / 100) =
      (z : ℚ) / 8 := by
  refine ⟨32 * (i 0)^2 + 25 * ((8 * i 1 + r.gamma1Quarter)^2 +
    (8 * i 2 + r.gamma2Quarter)^2) - 4 * e, ?_⟩
  unfold rationalStencilDiagonal WideWindowRow.gamma1 WideWindowRow.gamma2
  push_cast
  ring

private theorem shiftedGram_eq_eighth {d : ℚ} (h : ∃ z : ℤ, d = (z : ℚ) / 8)
    (a b : ℤ) :
    ∃ re im : ℤ, (d + (a : ℚ), (b : ℚ)) = ((re : ℚ) / 8, (im : ℚ) / 8) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨z + 8 * a, 8 * b, Prod.ext ?_ ?_⟩ <;> push_cast <;> ring

/-- Before interval elimination, the scaled exact real and imaginary
parts are integer multiples of one eighth. -/
theorem sourceEndpoint_scaledEntry_eq_eighth (r : WideWindowRow) (lower : Bool) (i j : Index) :
    ∃ re im : ℤ, (sourceEndpoint r lower).scaledEntry i j =
      ((re : ℚ) / 8, (im : ℚ) / 8) := by
  cases lower
  · unfold sourceEndpoint scaledGaussianMatrixEntry
    refine shiftedGram_eq_eighth ?_ _ _
    by_cases h : i = j
    · rw [ite_eq_left h]
      exact shiftedDiagonal_eq_eighth r i r.lowerHundredth
    · rw [ite_eq_right h]
      exact ⟨0, by simp⟩
  · unfold sourceEndpoint scaledGaussianHybridEntry
    refine shiftedGram_eq_eighth ?_ _ _
    by_cases h : i = j
    · rw [ite_eq_left h]
      exact shiftedDiagonal_eq_eighth r i r.upperHundredth
    · rw [ite_eq_right h]
      exact ⟨0, by simp⟩

/-- There is no initial rounding error for either literal endpoint,
with both real and imaginary endpoints computed as exact grid ticks. -/
theorem sourceEndpoint_enclosure_eq_ticks (r : WideWindowRow) (lower : Bool) (i j : Index) :
    ∃ re im : ℤ, encloseGaussian ((sourceEndpoint r lower).scaledEntry i j) =
      ⟨⟨re * 2 ^ 69, re * 2 ^ 69⟩, ⟨im * 2 ^ 69, im * 2 ^ 69⟩⟩ := by
  obtain ⟨re, im, h⟩ := sourceEndpoint_scaledEntry_eq_eighth r lower i j
  exact ⟨re, im, by simp only [h, encloseGaussian, encloseRat_eighth]⟩

end PeriodicAcoustic.Class61
