import PeriodicAcoustic.Class59FiniteAxialReduction

/-! The second-harmonic links incident to the two central axial rows,
and the exact first-harmonic form left after removing them. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59

/-- The four undirected lag-two edges incident to either center row. -/
def secondCenterEntry (y : Class43.TransverseCell) (r m : ℤ) : ℂ :=
  if (axialCenter r ∨ axialCenter m) ∧ (r - m = 2 ∨ r - m = -2) then
    fullSignedAxialEntry y r m
  else 0

def secondCenterQuadratic (y : Class43.TransverseCell) (u : ℤ → ℂ) : ℂ :=
  ∑ i : RetainedRow, ∑ j : RetainedRow, conj (u (retainedLabel i)) *
    secondCenterEntry y (retainedLabel i) (retainedLabel j) * u (retainedLabel j)

def remainingCenterQuadratic (y : Class43.TransverseCell) (u : ℤ → ℂ) : ℂ :=
  centeredQuadratic y u - secondCenterQuadratic y u

theorem fullSignedAxialEntry_conj (y : Class43.TransverseCell) (r m : ℤ) :
    conj (fullSignedAxialEntry y m r) = fullSignedAxialEntry y r m := by
  rw [fullSignedAxialEntry, map_mul, signedMomentumFactor_conj,
    ← Class38.axialSliceFourierCoeff_neg, neg_sub]
  rfl

private theorem directedPair_re (c z w : ℂ) :
    (conj z * c * w + conj w * conj c * z).re = 2 * (conj z * c * w).re := by
  have h : conj w * conj c * z = conj (conj z * c * w) := by
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [h, Complex.add_re, Complex.conj_re]
  ring

private theorem twoStepEntry_iff (r m : ℤ) :
    (axialCenter r ∨ axialCenter m) ∧ (r - m = 2 ∨ r - m = -2) ↔
      (r = 2 ∧ m = 0) ∨ (r = 1 ∧ m = -1) ∨ (r = 0 ∧ m = -2) ∨ (r = -1 ∧ m = -3) ∨
      (m = 2 ∧ r = 0) ∨ (m = 1 ∧ r = -1) ∨ (m = 0 ∧ r = -2) ∨ (m = -1 ∧ r = -3) := by
  unfold axialCenter
  omega

theorem secondCenterEntry_eq_zero_of_not_links (y : Class43.TransverseCell) (r m : ℤ)
    (h : ¬ ((r = 2 ∧ m = 0) ∨ (r = 1 ∧ m = -1) ∨ (r = 0 ∧ m = -2) ∨ (r = -1 ∧ m = -3) ∨
      (m = 2 ∧ r = 0) ∨ (m = 1 ∧ r = -1) ∨ (m = 0 ∧ r = -2) ∨ (m = -1 ∧ r = -3))) :
    secondCenterEntry y r m = 0 := by
  simp [secondCenterEntry, twoStepEntry_iff, h]

private theorem fullSignedAxialEntry_zero_of_far
    (y : Class43.TransverseCell) (r m : ℤ) (h : r - m < -2 ∨ 2 < r - m) :
    fullSignedAxialEntry y r m = 0 := by
  rw [fullSignedAxialEntry, Class56.axialSliceFourierCoeff_alpha_explicit]
  split_ifs <;> first | omega | simp

private theorem fullSignedAxialEntry_center_diag
    (y : Class43.TransverseCell) (n : ℤ) (h : axialCenter n) :
    fullSignedAxialEntry y n n = (Class56.axialAverage y : ℂ) := by
  rcases h with rfl | rfl <;>
    norm_num [fullSignedAxialEntry, signedMomentumFactor_diagonal, axialMomentumReal,
      Class56.axialSliceFourierCoeff_alpha_explicit]

private theorem diagTerm_re (a : ℝ) (z : ℂ) :
    (conj z * (a : ℂ) * z).re = a * ‖z‖ ^ 2 := by
  calc
    _ = ((a : ℂ) * (z * conj z)).re := by congr 1; ring
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

set_option maxHeartbeats 1000000 in
theorem remainingCenterQuadratic_re (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (remainingCenterQuadratic y u).re =
      Class56.axialAverage y * (‖u (-1)‖ ^ 2 + ‖u 0‖ ^ 2) +
      2 * (conj (u 1) * fullSignedAxialEntry y 1 0 * u 0).re +
      2 * (conj (u 0) * fullSignedAxialEntry y 0 (-1) * u (-1)).re +
      2 * (conj (u (-1)) * fullSignedAxialEntry y (-1) (-2) * u (-2)).re := by
  let edge (r m : ℤ) := conj (u r) * fullSignedAxialEntry y r m * u m
  have he (r m : ℤ) : (edge r m + edge m r).re = 2 * (edge r m).re := by
    dsimp only [edge]
    rw [← fullSignedAxialEntry_conj y m r]
    simpa only [Complex.conj_conj] using
      directedPair_re (fullSignedAxialEntry y r m) (u r) (u m)
  have h0 : (edge 0 0).re = Class56.axialAverage y * ‖u 0‖ ^ 2 := by
    dsimp only [edge]
    rw [fullSignedAxialEntry_center_diag y 0 (Or.inr rfl), diagTerm_re]
  have h1 : (edge (-1) (-1)).re = Class56.axialAverage y * ‖u (-1)‖ ^ 2 := by
    dsimp only [edge]
    rw [fullSignedAxialEntry_center_diag y (-1) (Or.inl rfl), diagTerm_re]
  have hs : remainingCenterQuadratic y u =
      edge 0 0 + edge (-1) (-1) + (edge 1 0 + edge 0 1) +
        (edge 0 (-1) + edge (-1) 0) + (edge (-1) (-2) + edge (-2) (-1)) := by
    unfold remainingCenterQuadratic centeredQuadratic secondCenterQuadratic
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool,
      retainedLabel, reflectedRow, centeredSignedEntry, secondCenterEntry, axialCenter]
    norm_num [fullSignedAxialEntry_zero_of_far, edge]
    ring
  rw [hs, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re, he, he, he, h0, h1]
  simp only [edge]
  ring

theorem axialCosineLoss_nonneg (y : Class43.TransverseCell) :
    0 ≤ axialCosineLoss y := by
  have h := Complex.abs_re_le_norm (fourier 1 (y 0))
  have hNorm : ‖(fourier 1 (y 0) : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  rw [hNorm] at h
  unfold axialCosineLoss
  linarith only [(abs_le.mp h).2]

theorem diagonalCosineLoss_nonneg (y : Class43.TransverseCell) :
    0 ≤ diagonalCosineLoss y := by
  have h := Complex.abs_re_le_norm (fourier 1 (y 0) * fourier 1 (y 1))
  have hNorm (j : Fin 2) : ‖(fourier 1 (y j) : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  rw [norm_mul, hNorm, hNorm, one_mul] at h
  unfold diagonalCosineLoss
  linarith only [(abs_le.mp h).2]

private theorem firstAxialHarmonic_norm_le_loss (y : Class43.TransverseCell) :
    ‖Class56.firstAxialHarmonic y‖ ≤ (1/4 : ℝ) * axialCosineLoss y := by
  have hnorm (j : Fin 2) : ‖(fourier 1 (y j) : ℂ)‖ = 1 := by
    rw [fourier_apply, Circle.norm_coe]
  unfold Class56.firstAxialHarmonic
  change ‖(axialCosineLoss y : ℂ) *
      ((3/20 : ℂ) * fourier 1 (y 0) -
        (Complex.I/10) * (fourier 1 (y 0) * fourier 1 (y 1)))‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (axialCosineLoss_nonneg y), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (axialCosineLoss_nonneg y)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hnorm, hnorm, norm_div, norm_div, Complex.norm_I]
  norm_num

private theorem firstEdge_norm_bounds (y : Class43.TransverseCell) :
    ‖fullSignedAxialEntry y 1 0‖ ≤ (1/2) * axialCosineLoss y ∧
    ‖fullSignedAxialEntry y 0 (-1)‖ ≤ (53/200) * axialCosineLoss y ∧
    ‖fullSignedAxialEntry y (-1) (-2)‖ ≤ (1/2) * axialCosineLoss y := by
  have hp : signedMomentumFactor 1 0 = 2 := by
    rw [signedMomentumFactor_same_sign 1 0 (by norm_num [axialSign])]
    norm_num [axialMomentumReal, axialSign]
  have hn : signedMomentumFactor (-1) (-2) = 2 := by
    rw [signedMomentumFactor_same_sign (-1) (-2) (by norm_num [axialSign])]
    norm_num [axialMomentumReal, axialSign]
  have hc : signedMomentumFactor 0 (-1) = (37/35 : ℂ) * Complex.I := by
    rw [signedMomentumFactor_opposite_sign 0 (-1) (by norm_num [axialSign])]
    norm_num [theta, axialSign, axialMomentumReal]
  have hb := firstAxialHarmonic_norm_le_loss y
  have hy := axialCosineLoss_nonneg y
  simp only [fullSignedAxialEntry, hp, hn, hc, Class56.axialSliceFourierCoeff_alpha_explicit]
  norm_num [norm_mul, norm_div, Complex.norm_I]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A Hermitian off-diagonal pair is bounded below by its Young charges. -/
theorem directedPair_lower_of_norm_le {b : ℝ} {c : ℂ} (hc : ‖c‖ ≤ b) (z w : ℂ) :
    -(2 * b * ‖z‖ * ‖w‖) ≤ 2 * (conj z * c * w).re := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (conj z * c * w))).1
  rw [norm_mul, norm_mul, Complex.norm_conj] at h
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (norm_nonneg z)) (norm_nonneg w)
  linarith only [h, hi]

/-- The remaining first-harmonic edges charge 0.8h to each outer row,
and their two center charges fit within the 0.6h center diagonal. -/
theorem remainingCenterQuadratic_with_outer_charge_ge
    (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    ‖u (-1)‖ ^ 2 + ‖u 0‖ ^ 2 ≤
      (remainingCenterQuadratic y u).re +
        (4/5 : ℝ) * axialCosineLoss y * (‖u (-2)‖ ^ 2 + ‖u 1‖ ^ 2) := by
  have hh := axialCosineLoss_nonneg y
  have hH := diagonalCosineLoss_nonneg y
  obtain ⟨hp, hc, hn⟩ := firstEdge_norm_bounds y
  have hp' := directedPair_lower_of_norm_le hp (u 1) (u 0)
  have hc' := directedPair_lower_of_norm_le hc (u 0) (u (-1))
  have hn' := directedPair_lower_of_norm_le hn (u (-1)) (u (-2))
  have hy (x z : ℝ) :
      axialCosineLoss y * (x*z) ≤
        axialCosineLoss y * ((4/5)*x^2+(5/16)*z^2) := by
    apply mul_le_mul_of_nonneg_left _ hh
    nlinarith only [sq_nonneg ((4/5)*x-(1/2)*z)]
  have hcenter : (53/100 : ℝ) * axialCosineLoss y * ‖u 0‖ * ‖u (-1)‖ ≤
      (53/200 : ℝ) * axialCosineLoss y * (‖u 0‖^2+‖u (-1)‖^2) := by
    have hm := mul_nonneg (show 0 ≤ (53/200 : ℝ) * axialCosineLoss y by positivity)
      (sq_nonneg (‖u 0‖ - ‖u (-1)‖))
    linarith only [hm]
  rw [remainingCenterQuadratic_re]
  change _ ≤ (1+(3/5)*axialCosineLoss y+(1/20)*diagonalCosineLoss y) * _ + _ + _ + _ + _
  have hh0 := mul_nonneg hh (sq_nonneg ‖u 0‖)
  have hh1 := mul_nonneg hh (sq_nonneg ‖u (-1)‖)
  have hH0 := mul_nonneg hH (sq_nonneg ‖u 0‖)
  have hH1 := mul_nonneg hH (sq_nonneg ‖u (-1)‖)
  linarith only [hp', hc', hn', hy ‖u 1‖ ‖u 0‖, hy ‖u (-2)‖ ‖u (-1)‖,
    hcenter, hh0, hh1, hH0, hH1]

end PeriodicAcoustic.Class62

