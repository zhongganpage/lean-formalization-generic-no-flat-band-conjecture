import PeriodicAcoustic.Class65SignedEntries

/-! The literal Class 65 center decomposition at both heights. The two
same-sign lag-two edges remain in the trace lower bound. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 Class62

def centeredEntry (p : DetuningRegime) (y : Class43.TransverseCell) (r m : ℤ) : ℂ :=
  if axialCenter r ∨ axialCenter m then p.signedAxialEntry y r m else 0

def centeredForm (p : DetuningRegime) (y : Class43.TransverseCell) (u : ℤ → ℂ) : ℂ :=
  ∑ i : RetainedRow, ∑ j : RetainedRow,
    conj (u (retainedLabel i))*p.centeredEntry y (retainedLabel i) (retainedLabel j)*u (retainedLabel j)

def centerPair (p : DetuningRegime) (y : Class43.TransverseCell) (u : ℤ → ℂ) (r m : ℤ) : ℝ :=
  (conj (u r)*p.signedAxialEntry y r m*u m).re

def firstCenterForm (p : DetuningRegime) (y : Class43.TransverseCell) (u : ℤ → ℂ) : ℝ :=
  Class56.axialAverage y*(‖u (-1)‖^2+‖u 0‖^2) +
    2*(p.centerPair y u 1 0+p.centerPair y u 0 (-1)+p.centerPair y u (-1) (-2))

def sameSignCenterForm (p : DetuningRegime) (y : Class43.TransverseCell) (u : ℤ → ℂ) : ℝ :=
  2*(p.centerPair y u 2 0+p.centerPair y u (-1) (-3))

def removedCenterForm (p : DetuningRegime) (y : Class43.TransverseCell) (u : ℤ → ℂ) : ℝ :=
  2*(p.centerPair y u 0 (-2)+p.centerPair y u 1 (-1))

private theorem diagonal_pair_re (a : ℝ) (z : ℂ) :
    (conj z*(a : ℂ)*z).re = a*‖z‖^2 := by
  calc
    _ = ((a : ℂ)*(z*conj z)).re := by congr 1; ring
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]

set_option maxHeartbeats 1000000 in
/-- The original center block decomposes into the first harmonics, the
retained same-sign second harmonics, and precisely two removed crossings. -/
theorem centeredForm_decompose (p : DetuningRegime) (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (p.centeredForm y u).re =
      p.firstCenterForm y u+p.sameSignCenterForm y u+p.removedCenterForm y u := by
  let e (r m : ℤ) := conj (u r)*p.signedAxialEntry y r m*u m
  have hPair (r m : ℤ) : (e r m+e m r).re = 2*p.centerPair y u r m := by
    have h : e m r = conj (e r m) := by
      simp only [e, map_mul, Complex.conj_conj, p.signedAxialEntry_conj]
      ring
    rw [h, Complex.add_re, Complex.conj_re]
    unfold centerPair
    change (e r m).re+(e r m).re = _
    ring
  have hDiag (n : ℤ) (hn : axialCenter n) :
      (e n n).re = Class56.axialAverage y*‖u n‖^2 := by
    simp only [e, p.signedAxialEntry_center_diag y n hn, diagonal_pair_re]
  have he : p.centeredForm y u = e 0 0+e (-1) (-1)+(e 1 0+e 0 1)+
      (e 0 (-1)+e (-1) 0)+(e (-1) (-2)+e (-2) (-1))+
      (e 2 0+e 0 2)+(e (-1) (-3)+e (-3) (-1))+(e 0 (-2)+e (-2) 0)+(e 1 (-1)+e (-1) 1) := by
    unfold centeredForm
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool,
      retainedLabel, reflectedRow, centeredEntry, axialCenter]
    norm_num [signedAxialEntry_zero_far, e]
    ring
  rw [he]
  simp only [firstCenterForm, sameSignCenterForm, removedCenterForm,
    Complex.add_re, hDiag 0 (Or.inr rfl), hDiag (-1) (Or.inl rfl)]
  have h1 := hPair 1 0
  have h2 := hPair 0 (-1)
  have h3 := hPair (-1) (-2)
  have h4 := hPair 2 0
  have h5 := hPair (-1) (-3)
  have h6 := hPair 0 (-2)
  have h7 := hPair 1 (-1)
  simp only [Complex.add_re] at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1,h2,h3,h4,h5,h6,h7]

private theorem firstHarmonic_norm_le_loss (y : Class43.TransverseCell) :
    ‖Class56.firstAxialHarmonic y‖ ≤ (1/4 : ℝ)*axialCosineLoss y := by
  have hnorm (j : Fin 2) : ‖(fourier 1 (y j) : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  unfold Class56.firstAxialHarmonic
  change ‖(axialCosineLoss y : ℂ)*((3/20 : ℂ)*fourier 1 (y 0)-
    (Complex.I/10)*(fourier 1 (y 0)*fourier 1 (y 1)))‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (axialCosineLoss_nonneg y), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (axialCosineLoss_nonneg y)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hnorm, hnorm, norm_div, norm_div, Complex.norm_I]
  norm_num

theorem firstCenterEntry_norm_bounds (p : DetuningRegime) (y : Class43.TransverseCell) :
    ‖p.signedAxialEntry y 1 0‖ ≤ (1/2)*axialCosineLoss y ∧
    ‖p.signedAxialEntry y 0 (-1)‖ ≤ (53/200)*axialCosineLoss y ∧
    ‖p.signedAxialEntry y (-1) (-2)‖ ≤ (1/2)*axialCosineLoss y := by
  have hp : p.signedMomentumFactor 1 0 = 2 := by
    rw [p.signedMomentumFactor_same_sign 1 0 (by norm_num [axialSign])]
    norm_num [axialMomentumReal, axialSign]
  have hn : p.signedMomentumFactor (-1) (-2) = 2 := by
    rw [p.signedMomentumFactor_same_sign (-1) (-2) (by norm_num [axialSign])]
    norm_num [axialMomentumReal, axialSign]
  have hc : p.signedMomentumFactor 0 (-1) =
      ((((p.theta : ℝ)^2+1/4)/(p.theta : ℝ) : ℝ) : ℂ)*Complex.I := by
    rw [p.signedMomentumFactor_opposite_sign 0 (-1) (by norm_num [axialSign])]
    norm_num [axialMomentumReal, axialSign]
  have ha : 0 ≤ ((p.theta : ℝ)^2+1/4)/(p.theta : ℝ) := by
    have hp := p.theta_pos
    positivity
  have hcap : ((p.theta : ℝ)^2+1/4)/(p.theta : ℝ) ≤ 53/50 := by
    cases p <;> norm_num [theta]
  have hcN : ‖p.signedMomentumFactor 0 (-1)‖ = ((p.theta : ℝ)^2+1/4)/(p.theta : ℝ) := by
    rw [hc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hb := firstHarmonic_norm_le_loss y
  simp only [signedAxialEntry, norm_mul, hcN, hp, hn, Class56.axialSliceFourierCoeff_alpha_explicit]
  norm_num
  refine ⟨by linarith only [hb], ?_, by linarith only [hb]⟩
  have hM := mul_le_mul_of_nonneg_right hcap (norm_nonneg (Class56.firstAxialHarmonic y))
  linarith only [hM, hb]

theorem firstCenterForm_with_outer_charge_ge (p : DetuningRegime) (y : Class43.TransverseCell)
    (u : ℤ → ℂ) :
    ‖u (-1)‖^2+‖u 0‖^2 ≤ p.firstCenterForm y u+
      (4/5 : ℝ)*axialCosineLoss y*(‖u (-2)‖^2+‖u 1‖^2) := by
  have hh := axialCosineLoss_nonneg y
  have hH := diagonalCosineLoss_nonneg y
  obtain ⟨hp,hc,hn⟩ := p.firstCenterEntry_norm_bounds y
  have hp' := directedPair_lower_of_norm_le hp (u 1) (u 0)
  have hc' := directedPair_lower_of_norm_le hc (u 0) (u (-1))
  have hn' := directedPair_lower_of_norm_le hn (u (-1)) (u (-2))
  have hy (x z : ℝ) : axialCosineLoss y*(x*z) ≤
      axialCosineLoss y*((4/5)*x^2+(5/16)*z^2) := by
    apply mul_le_mul_of_nonneg_left _ hh
    nlinarith only [sq_nonneg ((4/5)*x-(1/2)*z)]
  have hcenter : (53/100 : ℝ)*axialCosineLoss y*‖u 0‖*‖u (-1)‖ ≤
      (53/200 : ℝ)*axialCosineLoss y*(‖u 0‖^2+‖u (-1)‖^2) := by
    have hm := mul_nonneg (show 0 ≤ (53/200 : ℝ)*axialCosineLoss y by positivity)
      (sq_nonneg (‖u 0‖-‖u (-1)‖))
    linarith only [hm]
  unfold firstCenterForm centerPair
  change _ ≤ (1+(3/5)*axialCosineLoss y+(1/20)*diagonalCosineLoss y)*_+_+_
  linarith only [hp', hc', hn', hy ‖u 1‖ ‖u 0‖, hy ‖u (-2)‖ ‖u (-1)‖, hcenter,
    mul_nonneg hh (sq_nonneg ‖u 0‖), mul_nonneg hh (sq_nonneg ‖u (-1)‖),
    mul_nonneg hH (sq_nonneg ‖u 0‖), mul_nonneg hH (sq_nonneg ‖u (-1)‖)]

theorem sameSignCenterEntry_norm (p : DetuningRegime) (y : Class43.TransverseCell) :
    ‖p.signedAxialEntry y 2 0‖ = 147/100 ∧ ‖p.signedAxialEntry y (-1) (-3)‖ = 147/100 := by
  have hp : p.signedMomentumFactor 2 0 = 3 := by
    rw [p.signedMomentumFactor_same_sign 2 0 (by norm_num [axialSign])]
    norm_num [axialMomentumReal, axialSign]
  have hn : p.signedMomentumFactor (-1) (-3) = 3 := by
    rw [p.signedMomentumFactor_same_sign (-1) (-3) (by norm_num [axialSign])]
    norm_num [axialMomentumReal, axialSign]
  simp only [signedAxialEntry, hp, hn, Class56.axialSliceFourierCoeff_alpha_explicit]
  norm_num [norm_mul, Class56.secondAxialHarmonic_norm]

theorem sameSignCenterForm_lower (p : DetuningRegime) (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    -2*((147/100)*‖u 0‖*‖u 2‖+(147/100)*‖u (-1)‖*‖u (-3)‖) ≤ p.sameSignCenterForm y u := by
  obtain ⟨hp,hn⟩ := p.sameSignCenterEntry_norm y
  have h₁ := directedPair_lower_of_norm_le hp.le (u 2) (u 0)
  have h₂ := directedPair_lower_of_norm_le hn.le (u (-1)) (u (-3))
  unfold sameSignCenterForm centerPair
  linarith only [h₁,h₂]

end PeriodicAcoustic.Class65.DetuningRegime
