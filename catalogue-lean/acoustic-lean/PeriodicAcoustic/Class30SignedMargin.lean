import PeriodicAcoustic.Class30BoundarySpectralSum

/-! The exact positive margin of the first-harmonic signed comparison. -/

noncomputable section

namespace PeriodicAcoustic.Class30

theorem signedMargin_of_firstHarmonic_cross_bound
    (r X Y cross : ℝ) (hr : 0 ≤ r) (h₁ : r < 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hCross : |cross| ≤ 2*Real.pi*firstHarmonicAtanh r*Real.sqrt (X*Y)) :
    Real.pi*(1-firstHarmonicAtanh r)*(X+Y) ≤ Real.pi*(X+Y)+cross := by
  have hAM : 2*Real.sqrt (X*Y) ≤ X+Y := by
    rw [Real.sqrt_mul hX]
    nlinarith only [sq_nonneg (Real.sqrt X-Real.sqrt Y),Real.sq_sqrt hX,Real.sq_sqrt hY]
  have hGain : 0 ≤ Real.pi*firstHarmonicAtanh r :=
    mul_nonneg Real.pi_pos.le (firstHarmonicAtanh_nonneg r hr h₁)
  have hc := mul_le_mul_of_nonneg_left hAM hGain
  have hp : -(2*Real.pi*firstHarmonicAtanh r*Real.sqrt (X*Y)) ≤ cross := (abs_le.mp hCross).1
  have hLow : -(Real.pi*firstHarmonicAtanh r*(X+Y)) ≤ cross := by
    exact (neg_le_neg (by nlinarith only [hc])).trans hp
  calc
    _ = Real.pi*(X+Y)-(Real.pi*firstHarmonicAtanh r*(X+Y)) := by ring
    _ ≤ _ := by linarith only [hLow]

theorem signedPairing_pos_of_contrast_lt_exp_four
    (r X Y cross : ℝ) (hr : 0 ≤ r) (h₁ : r < 1)
    (hContrast : firstHarmonicContrast r < Real.exp 4)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hSum : 0 < X+Y)
    (hCross : |cross| ≤ 2*Real.pi*firstHarmonicAtanh r*Real.sqrt (X*Y)) :
    0 < Real.pi*(X+Y)+cross := by
  have hAtanh := (firstHarmonicContrast_lt_exp_four_iff r hr h₁).mp hContrast
  have hPos : 0 < Real.pi*(1-firstHarmonicAtanh r)*(X+Y) :=
    mul_pos (mul_pos Real.pi_pos (sub_pos.mpr hAtanh)) hSum
  exact hPos.trans_le (signedMargin_of_firstHarmonic_cross_bound r X Y cross hr h₁ hX hY hCross)

end PeriodicAcoustic.Class30
