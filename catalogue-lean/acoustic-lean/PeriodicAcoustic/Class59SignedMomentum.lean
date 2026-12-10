import PeriodicAcoustic.Class59NormalizedRows

/-! Polarize the divided signed pairing at the literal Class 59 tilt. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class59

def axialMomentumReal (n : ℤ) : ℝ := (n : ℝ)+1/2

def axialSign (n : ℤ) : ℝ := if 0 ≤ n then 1 else -1

theorem normalizedAxialMomentum_eq (n : ℤ) :
    normalizedAxialMomentum n = (axialMomentumReal n : ℂ)+(theta : ℂ)*Complex.I := by
  simp [normalizedAxialMomentum,axialMomentumReal]

/-- Multiplier of the axial material coefficient in the Hermitian
polarization of the divided signed form. -/
def signedMomentumFactor (n m : ℤ) : ℂ :=
  ((axialSign n : ℂ)*normalizedAxialMomentum n*normalizedAxialMomentum m -
    (axialSign m : ℂ)*conj (normalizedAxialMomentum n)*conj (normalizedAxialMomentum m)) /
      (2*(theta : ℂ)*Complex.I)

theorem signedMomentumFactor_same_sign (n m : ℤ) (h : axialSign m = axialSign n) :
    signedMomentumFactor n m = (axialSign n*(axialMomentumReal n+axialMomentumReal m) : ℝ) := by
  rw [signedMomentumFactor,h,normalizedAxialMomentum_eq,normalizedAxialMomentum_eq]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  have hd : (2*(theta : ℂ)*Complex.I) ≠ 0 := by
    unfold theta
    simp
  apply (div_eq_iff hd).mpr
  push_cast
  ring

theorem signedMomentumFactor_opposite_sign (n m : ℤ) (h : axialSign m = -axialSign n) :
    signedMomentumFactor n m =
      ((axialSign n*(theta^2-axialMomentumReal n*axialMomentumReal m)/theta : ℝ) : ℂ)*Complex.I := by
  rw [signedMomentumFactor,h,normalizedAxialMomentum_eq,normalizedAxialMomentum_eq]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  have hd : (2*(theta : ℂ)*Complex.I) ≠ 0 := by
    unfold theta
    simp
  apply (div_eq_iff hd).mpr
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.div_re,Complex.div_im,Complex.normSq_apply,theta] <;> ring

theorem signedMomentumFactor_conj (n m : ℤ) :
    conj (signedMomentumFactor m n) = signedMomentumFactor n m := by
  unfold signedMomentumFactor
  simp only [map_div₀,map_mul,map_sub,Complex.conj_ofReal,Complex.conj_conj,
    Complex.conj_I,map_ofNat,mul_neg,div_neg]
  rw [← neg_div]
  congr 1
  ring

theorem axialSign_momentum_eq_abs (n : ℤ) :
    axialSign n*axialMomentumReal n = |axialMomentumReal n| := by
  by_cases hn : 0 ≤ n
  · have hp : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [axialSign,ite_eq_left hn,one_mul,abs_of_nonneg (by unfold axialMomentumReal; linarith)]
  · have hn' : n ≤ -1 := by omega
    have hp : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    rw [axialSign,ite_eq_right hn,neg_one_mul,abs_of_nonpos (by unfold axialMomentumReal; linarith)]

theorem signedMomentumFactor_diagonal (n : ℤ) :
    signedMomentumFactor n n = (2*|axialMomentumReal n| : ℝ) := by
  rw [signedMomentumFactor_same_sign n n rfl]
  have he : axialSign n*(axialMomentumReal n+axialMomentumReal n) = 2*|axialMomentumReal n| := by
    rw [← axialSign_momentum_eq_abs]
    ring
  exact congrArg Complex.ofReal he

end PeriodicAcoustic.Class59
