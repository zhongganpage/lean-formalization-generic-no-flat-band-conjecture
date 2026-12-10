import PeriodicAcoustic.Class62RemovedCenterEntries
import PeriodicAcoustic.Class65CrossingEntry

/-! The divided signed axial entries at both Class 65 phase heights.
Within either sign half the entries have no dependence on the height. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 (axialSign axialMomentumReal axialCenter outerLabel)

theorem normalizedAxialMomentum_eq (p : DetuningRegime) (n : ℤ) :
    p.normalizedAxialMomentum n = (axialMomentumReal n : ℂ)+((p.theta : ℝ) : ℂ)*Complex.I := by
  simp [normalizedAxialMomentum, axialMomentumReal]

def signedMomentumFactor (p : DetuningRegime) (n m : ℤ) : ℂ :=
  ((axialSign n : ℂ)*p.normalizedAxialMomentum n*p.normalizedAxialMomentum m -
    (axialSign m : ℂ)*conj (p.normalizedAxialMomentum n)*conj (p.normalizedAxialMomentum m))/
      (2*((p.theta : ℝ) : ℂ)*Complex.I)

private theorem signedDenom_ne_zero (p : DetuningRegime) :
    2*((p.theta : ℝ) : ℂ)*Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr p.theta_pos.ne')) Complex.I_ne_zero

theorem signedMomentumFactor_same_sign (p : DetuningRegime) (n m : ℤ)
    (h : axialSign m = axialSign n) :
    p.signedMomentumFactor n m = (axialSign n*(axialMomentumReal n+axialMomentumReal m) : ℝ) := by
  rw [signedMomentumFactor, h, p.normalizedAxialMomentum_eq, p.normalizedAxialMomentum_eq]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  apply (div_eq_iff p.signedDenom_ne_zero).mpr
  push_cast
  ring

theorem signedMomentumFactor_opposite_sign (p : DetuningRegime) (n m : ℤ)
    (h : axialSign m = -axialSign n) :
    p.signedMomentumFactor n m =
      ((axialSign n*((p.theta : ℝ)^2-axialMomentumReal n*axialMomentumReal m)/(p.theta : ℝ) : ℝ) : ℂ)*
        Complex.I := by
  rw [signedMomentumFactor, h, p.normalizedAxialMomentum_eq, p.normalizedAxialMomentum_eq]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  apply (div_eq_iff p.signedDenom_ne_zero).mpr
  cases p <;> apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply, theta] <;> ring

theorem signedMomentumFactor_conj (p : DetuningRegime) (n m : ℤ) :
    conj (p.signedMomentumFactor m n) = p.signedMomentumFactor n m := by
  unfold signedMomentumFactor
  simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_conj,
    Complex.conj_I, map_ofNat, mul_neg, div_neg]
  rw [← neg_div]
  congr 1
  ring

def signedAxialEntry (p : DetuningRegime) (y : Class43.TransverseCell) (n m : ℤ) : ℂ :=
  p.signedMomentumFactor n m*Class37.axialSliceFourierCoeff Class49.alpha y (n-m)

theorem signedAxialEntry_same_sign (p : DetuningRegime) (y : Class43.TransverseCell) (n m : ℤ)
    (h : axialSign m = axialSign n) :
    p.signedAxialEntry y n m = Class59.fullSignedAxialEntry y n m := by
  rw [signedAxialEntry, Class59.fullSignedAxialEntry, p.signedMomentumFactor_same_sign n m h,
    Class59.signedMomentumFactor_same_sign n m h]

theorem signedAxialEntry_conj (p : DetuningRegime) (y : Class43.TransverseCell) (n m : ℤ) :
    conj (p.signedAxialEntry y m n) = p.signedAxialEntry y n m := by
  rw [signedAxialEntry, map_mul, p.signedMomentumFactor_conj, ← Class38.axialSliceFourierCoeff_neg, neg_sub]
  rfl

theorem signedAxialEntry_zero_far (p : DetuningRegime) (y : Class43.TransverseCell) (n m : ℤ)
    (h : n-m < -2 ∨ 2 < n-m) : p.signedAxialEntry y n m = 0 := by
  rw [signedAxialEntry, Class56.axialSliceFourierCoeff_alpha_explicit]
  split_ifs <;> first | omega | simp

theorem signedAxialEntry_outer (p : DetuningRegime) (y : Class43.TransverseCell) (s : Bool)
    {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    p.signedAxialEntry y (outerLabel s n) (outerLabel s m) =
      Class59.fullSignedAxialEntry y (outerLabel s n) (outerLabel s m) := by
  apply p.signedAxialEntry_same_sign
  cases s
  · simp [axialSign, outerLabel, show 0 ≤ n by omega, show 0 ≤ m by omega]
  · simp [axialSign, outerLabel, show ¬ n ≤ -1 by omega, show ¬ m ≤ -1 by omega]

theorem signedAxialEntry_cross_outer (p : DetuningRegime) (y : Class43.TransverseCell) (s : Bool)
    {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    p.signedAxialEntry y (outerLabel s n) (outerLabel (!s) m) = 0 := by
  rw [signedAxialEntry, Class59.differentOuterAxialEntry_zero hn hm]
  exact mul_zero _

theorem signedAxialEntry_center_diag (p : DetuningRegime) (y : Class43.TransverseCell) (n : ℤ)
    (hn : axialCenter n) : p.signedAxialEntry y n n = (Class56.axialAverage y : ℂ) := by
  rw [p.signedAxialEntry_same_sign y n n rfl]
  rcases hn with rfl | rfl <;>
    norm_num [Class59.fullSignedAxialEntry, Class59.signedMomentumFactor_diagonal, axialMomentumReal,
      Class56.axialSliceFourierCoeff_alpha_explicit]

end PeriodicAcoustic.Class65.DetuningRegime
