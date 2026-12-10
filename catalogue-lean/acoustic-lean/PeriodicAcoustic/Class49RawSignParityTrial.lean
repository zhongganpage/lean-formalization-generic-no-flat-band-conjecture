import PeriodicAcoustic.Class49RawSignSlice

/-! The exact normalized finite raw-sign trial on the two sides of a
chosen nondegenerate axial parity sector. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class49

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A pair of finite axial amplitudes contributes this signed imaginary
density before multiplying by the squared transverse envelope. -/
def rawSignPairDensity (s τ : ℝ) (r m : ℤ) (a b : ℂ) (y : TransverseCell) : ℝ :=
  (Class48.signedRowFactor (rawSignRowSign s r) (rawSignRowSign s m)
    (rawSignMomentum s r) (rawSignMomentum s m) τ *
      (axialSliceFourierCoeff alpha y (r-m)*(conj a*b))).re

/-- The two blocks start at the first labels on either side of zero. -/
def parityTrialRow (r : ℤ) (e : Fin 2) (n : Fin 5) : ℤ :=
  if e = 0 then r+2*(n.val : ℤ) else r-2*((n.val : ℤ)+1)

/-- The two real scales are combined with relative complex phase I. -/
def parityTrialAmplitude (x y : ℝ) (e : Fin 2) (n : Fin 5) : ℂ :=
  if e = 0 then ((x*(SignMinor.trial n.val : ℝ) : ℝ) : ℂ)
  else Complex.I*((y*(SignMinor.trial n.val : ℝ) : ℝ) : ℂ)

theorem parityTrialRow_injective (r : ℤ) :
    Function.Injective (fun p : Fin 2 × Fin 5 => parityTrialRow r p.1 p.2) := by
  rintro ⟨e,n⟩ ⟨f,m⟩ h
  fin_cases e <;> fin_cases f <;> simp only [parityTrialRow,Fin.isValue,Prod.mk.injEq] at h ⊢
  all_goals try omega
  all_goals exact ⟨True.intro,Fin.ext (by omega)⟩

def parityTrialDensity (s τ : ℝ) (r : ℤ) (x y : ℝ) (z : TransverseCell) : ℝ :=
  ∑ e : Fin 2, ∑ n : Fin 5, ∑ f : Fin 2, ∑ m : Fin 5,
    rawSignPairDensity s τ (parityTrialRow r e n) (parityTrialRow r f m)
      (parityTrialAmplitude x y e n) (parityTrialAmplitude x y f m) z

private def zeroSliceCoeff (j : ℤ) : ℝ :=
  if j = 0 then 1 else if j = 2 ∨ j = -2 then (SignMinor.coupling : ℝ) else 0

private theorem zeroSliceCoeff_eq (j : ℤ) :
    axialSliceFourierCoeff alpha 0 j = (zeroSliceCoeff j : ℂ) := by
  rw [axialSliceFourierCoeff_alpha_zero]
  unfold zeroSliceCoeff SignMinor.coupling
  split_ifs <;> norm_num

private theorem parityTrialMomentum_pos {s offset : ℝ} {r : ℤ}
    (h : rawSignMomentum s r = 4*Real.pi*offset) (n : Fin 5) :
    rawSignMomentum s (parityTrialRow r 0 n) = 4*Real.pi*(offset+n.val) := by
  simp only [parityTrialRow,ite_true]
  unfold rawSignMomentum at h ⊢
  push_cast
  linear_combination h

private theorem parityTrialMomentum_neg {s offset : ℝ} {r : ℤ}
    (h : rawSignMomentum s r = 4*Real.pi*offset) (n : Fin 5) :
    rawSignMomentum s (parityTrialRow r 1 n) = -(4*Real.pi*(1-offset+n.val)) := by
  simp only [parityTrialRow,one_ne_zero,ite_false]
  unfold rawSignMomentum at h ⊢
  push_cast
  linear_combination h

private theorem parityTrialSign_pos {s offset : ℝ} {r : ℤ}
    (h : rawSignMomentum s r = 4*Real.pi*offset) (hoffset : 0 < offset) (n : Fin 5) :
    rawSignRowSign s (parityTrialRow r 0 n) = 1 := by
  rw [rawSignRowSign,parityTrialMomentum_pos h,ite_eq_left (by positivity)]

private theorem parityTrialSign_neg {s offset : ℝ} {r : ℤ}
    (h : rawSignMomentum s r = 4*Real.pi*offset) (hoffset : offset < 1) (n : Fin 5) :
    rawSignRowSign s (parityTrialRow r 1 n) = -1 := by
  rw [rawSignRowSign,parityTrialMomentum_neg h]
  have hm : 0 < 1-offset+(n.val:ℝ) := add_pos_of_pos_of_nonneg (sub_pos.mpr hoffset) (by positivity)
  rw [ite_eq_right (not_le_of_gt (neg_neg_of_pos (by positivity : 0 < 4*Real.pi*(1-offset+n.val))))]

private theorem parityTrialLag_pos_pos (r : ℤ) (n m : Fin 5) :
    parityTrialRow r 0 n-parityTrialRow r 0 m = 2*((n.val:ℤ)-m.val) := by
  simp only [parityTrialRow,ite_true]
  ring

private theorem parityTrialLag_neg_neg (r : ℤ) (n m : Fin 5) :
    parityTrialRow r 1 n-parityTrialRow r 1 m = 2*((m.val:ℤ)-n.val) := by
  simp only [parityTrialRow,one_ne_zero,ite_false]
  ring

private theorem parityTrialLag_pos_neg (r : ℤ) (n m : Fin 5) :
    parityTrialRow r 0 n-parityTrialRow r 1 m = 2*((n.val:ℤ)+m.val+1) := by
  simp only [parityTrialRow,one_ne_zero,ite_false,ite_true]
  ring

private theorem parityTrialLag_neg_pos (r : ℤ) (n m : Fin 5) :
    parityTrialRow r 1 n-parityTrialRow r 0 m = -(2*((n.val:ℤ)+m.val+1)) := by
  simp only [parityTrialRow,one_ne_zero,ite_false,ite_true]
  ring

private theorem parityTrialDensity_pos_pos {s τ offset x y : ℝ} {r : ℤ}
    (h : rawSignMomentum s r = 4*Real.pi*offset) (hoffset : 0 < offset) :
    (∑ n : Fin 5, ∑ m : Fin 5,
      rawSignPairDensity s τ (parityTrialRow r 0 n) (parityTrialRow r 0 m)
        (parityTrialAmplitude x y 0 n) (parityTrialAmplitude x y 0 m) 0) =
      τ*(4*Real.pi)*SignMinor.diagonal offset*x^2 := by
  simp only [rawSignPairDensity,parityTrialMomentum_pos h,parityTrialSign_pos h hoffset,
    Class48.signedRowFactor_sameSign,parityTrialLag_pos_pos,zeroSliceCoeff_eq,
    parityTrialAmplitude,ite_true,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  norm_num [Fin.sum_univ_succ,SignMinor.trial,SignMinor.diagonal,SignMinor.intercept_exact,
    SignMinor.slope_exact,zeroSliceCoeff,SignMinor.coupling]
  ring

private theorem parityTrialDensity_neg_neg {s τ offset x y : ℝ} {r : ℤ}
    (h : rawSignMomentum s r = 4*Real.pi*offset) (hoffset : offset < 1) :
    (∑ n : Fin 5, ∑ m : Fin 5,
      rawSignPairDensity s τ (parityTrialRow r 1 n) (parityTrialRow r 1 m)
        (parityTrialAmplitude x y 1 n) (parityTrialAmplitude x y 1 m) 0) =
      τ*(4*Real.pi)*SignMinor.diagonal (1-offset)*y^2 := by
  simp only [rawSignPairDensity,parityTrialMomentum_neg h,parityTrialSign_neg h hoffset,
    Class48.signedRowFactor_sameSign,parityTrialLag_neg_neg,zeroSliceCoeff_eq,
    parityTrialAmplitude,one_ne_zero,ite_false,map_mul,Complex.conj_I,Complex.conj_ofReal]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,zero_mul,mul_zero,one_mul,
    add_zero,zero_add,sub_zero,zero_sub,neg_zero]
  norm_num [Fin.sum_univ_succ,SignMinor.trial,SignMinor.diagonal,SignMinor.intercept_exact,
    SignMinor.slope_exact,zeroSliceCoeff,SignMinor.coupling]
  ring

private theorem parityTrialDensity_pos_neg {s τ offset x y : ℝ} {r : ℤ}
    (h : rawSignMomentum s r = 4*Real.pi*offset) (hoffset₀ : 0 < offset) (hoffset₁ : offset < 1) :
    (∑ n : Fin 5, ∑ m : Fin 5,
      rawSignPairDensity s τ (parityTrialRow r 0 n) (parityTrialRow r 1 m)
        (parityTrialAmplitude x y 0 n) (parityTrialAmplitude x y 1 m) 0) =
      -(SignMinor.coupling : ℝ)*((4*Real.pi)^2*offset*(1-offset)+τ^2)*x*y := by
  simp only [rawSignPairDensity,parityTrialMomentum_pos h,parityTrialMomentum_neg h,
    parityTrialSign_pos h hoffset₀,parityTrialSign_neg h hoffset₁,Class48.signedRowFactor_opposingSign,
    parityTrialLag_pos_neg,zeroSliceCoeff_eq,parityTrialAmplitude,one_ne_zero,ite_true,ite_false,
    Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add,sub_zero,zero_sub]
  norm_num [Fin.sum_univ_succ,SignMinor.trial,zeroSliceCoeff,SignMinor.coupling]
  ring

private theorem parityTrialDensity_neg_pos {s τ offset x y : ℝ} {r : ℤ}
    (h : rawSignMomentum s r = 4*Real.pi*offset) (hoffset₀ : 0 < offset) (hoffset₁ : offset < 1) :
    (∑ n : Fin 5, ∑ m : Fin 5,
      rawSignPairDensity s τ (parityTrialRow r 1 n) (parityTrialRow r 0 m)
        (parityTrialAmplitude x y 1 n) (parityTrialAmplitude x y 0 m) 0) =
      -(SignMinor.coupling : ℝ)*((4*Real.pi)^2*offset*(1-offset)+τ^2)*x*y := by
  have hFactor (p q : ℝ) : Class48.signedRowFactor (-1) 1 p q τ =
      Complex.I*(((-1 : ℝ)*(τ^2-p*q) : ℝ) : ℂ) := by
    simpa only [neg_neg] using Class48.signedRowFactor_opposingSign (-1) p q τ
  simp only [rawSignPairDensity,parityTrialMomentum_pos h,parityTrialMomentum_neg h,
    parityTrialSign_pos h hoffset₀,parityTrialSign_neg h hoffset₁,hFactor,parityTrialLag_neg_pos,zeroSliceCoeff_eq,
    parityTrialAmplitude,one_ne_zero,ite_true,ite_false,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,zero_mul,mul_zero,one_mul,
    add_zero,zero_add,sub_zero,zero_sub,neg_zero]
  norm_num [Fin.sum_univ_succ,SignMinor.trial,zeroSliceCoeff,SignMinor.coupling]
  ring

/-- The negative finite trial density persists for all nonzero heights
and every real axial phase at the distinguished transverse point. -/
theorem exists_parityTrialDensity_zero_neg (s τ : ℝ) (hτ : τ ≠ 0) :
    ∃ (r : ℤ) (x y : ℝ), parityTrialDensity s τ r x y 0 < 0 := by
  obtain ⟨r,offset,hoffset₀,hoffset₁,h⟩ := exists_rawSignParityOffset s
  let L := 4*Real.pi
  have hL : 0 < L := by dsimp only [L]; positivity
  let A := τ*L*SignMinor.diagonal offset
  let B := τ*L*SignMinor.diagonal (1-offset)
  let C := (SignMinor.coupling : ℝ)*(L^2*offset*(1-offset)+τ^2)
  have hHeight : τ/L ≠ 0 := div_ne_zero hτ hL.ne'
  have hScale : C = (τ*L)*SignMinor.crossing offset (τ/L) := by
    unfold C SignMinor.crossing
    field_simp [hτ,hL.ne']
  have hDet : A*B-C^2 < 0 := by
    have hD := SignMinor.minor_det_negative offset (τ/L) hHeight
    have he : A*B-C^2 = (τ*L)^2*(SignMinor.diagonal offset*SignMinor.diagonal (1-offset) -
        SignMinor.crossing offset (τ/L)^2) := by
      rw [hScale]
      unfold A B
      ring
    rw [he]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (mul_ne_zero hτ hL.ne')) hD
  obtain ⟨x,y,hxy⟩ := exists_negative_binary_quadratic hDet
  refine ⟨r,x,y,?_⟩
  have he : parityTrialDensity s τ r x y 0 = A*x^2+B*y^2-2*C*x*y := by
    unfold parityTrialDensity
    simp only [Fin.sum_univ_two,Finset.sum_add_distrib]
    rw [parityTrialDensity_pos_pos h hoffset₀,parityTrialDensity_pos_neg h hoffset₀ hoffset₁,
      parityTrialDensity_neg_pos h hoffset₀ hoffset₁,parityTrialDensity_neg_neg h hoffset₁]
    unfold A B C L
    ring
  rwa [he]

end PeriodicAcoustic.Class49
