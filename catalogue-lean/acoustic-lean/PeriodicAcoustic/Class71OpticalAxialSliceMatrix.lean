import PeriodicAcoustic.Class71OpticalAxialLagOperator
import PeriodicAcoustic.Class71OpticalFirstOrderPanel
import PeriodicAcoustic.Class67SeparatedGraph

/-! The optical axial first-order sign commutator has the literal
Fourier matrix on each transverse slice. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class60 Class67

attribute [local instance] circleHaarMeasureSpace

def opticalAxialSliceCommMatrix (a q : C(Cell,ℝ)) (y : TransverseCell) (n m : ℤ) : ℂ :=
  ((axialMomentumSign (1/2) m-axialMomentumSign (1/2) n : ℝ) : ℂ) *
    (((2*Real.pi*axialMomentum (1/2) m : ℝ) : ℂ)*axialSliceFourierCoeff a y (n-m) -
      Complex.I*axialSliceFourierCoeff q y (n-m))

private theorem opticalAxialMomentumSign_abs (n : ℤ) :
    |axialMomentumSign (1/2) n| = 1 := by
  unfold axialMomentumSign
  split <;> norm_num

theorem opticalAxialSliceCommMatrix_norm_le (a q : C(Cell,ℝ)) (y : TransverseCell) (n m : ℤ) :
    ‖opticalAxialSliceCommMatrix a q y n m‖ ≤
      (4*Real.pi*|((n-m : ℤ) : ℝ)|)*‖axialSliceFourierCoeff a y (n-m)‖ +
      2*‖axialSliceFourierCoeff q y (n-m)‖ := by
  let s := axialMomentumSign (1/2) m-axialMomentumSign (1/2) n
  let p := axialMomentum (1/2) m
  let A := axialSliceFourierCoeff a y (n-m)
  let Q := axialSliceFourierCoeff q y (n-m)
  have hs : |s| ≤ 2 := by
    have h := abs_sub (axialMomentumSign (1/2) m) (axialMomentumSign (1/2) n)
    rw [opticalAxialMomentumSign_abs m,opticalAxialMomentumSign_abs n] at h
    norm_num at h
    exact h
  have hp := optical_axialSignDifference_mulMomentum_le (1/2) n m
  change |s*p| ≤ 2*|((n-m : ℤ) : ℝ)| at hp
  have h : |s*(2*Real.pi*p)| ≤ 4*Real.pi*|((n-m : ℤ) : ℝ)| := by
    rw [show s*(2*Real.pi*p) = (2*Real.pi)*(s*p) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    calc
      _ ≤ (2*Real.pi)*(2*|((n-m : ℤ) : ℝ)|) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  change ‖(s : ℂ)*(((2*Real.pi*p : ℝ) : ℂ)*A-Complex.I*Q)‖ ≤ _
  rw [mul_sub,← mul_assoc,← mul_assoc,← Complex.ofReal_mul]
  calc
    _ ≤ ‖((s*(2*Real.pi*p) : ℝ) : ℂ)*A‖+‖(s : ℂ)*Complex.I*Q‖ := norm_sub_le _ _
    _ = |s*(2*Real.pi*p)| *‖A‖+|s| *‖Q‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul,abs_mul,mul_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

def opticalAxialSliceCommEnvelope (a q : C(Cell,ℝ)) (j : ℤ) : ℝ :=
  (4*Real.pi*|(j:ℝ)|)*axialSliceEnvelope a a.continuous j +
    2*axialSliceEnvelope q q.continuous j

theorem opticalAxialSliceCommEnvelope_nonneg (a q : C(Cell,ℝ)) (j : ℤ) :
    0 ≤ opticalAxialSliceCommEnvelope a q j := by
  apply add_nonneg
  · exact mul_nonneg (by positivity) (axialSliceEnvelope_nonneg a a.continuous j)
  · exact mul_nonneg (by norm_num) (axialSliceEnvelope_nonneg q q.continuous j)

theorem opticalAxialSliceCommEnvelope_summable (a q : C(Cell,ℝ))
    (ha : Summable (fun j => oppositeLagWeight 1 j * axialSliceEnvelope a a.continuous j))
    (hq : Summable (fun j => oppositeLagWeight 1 j * axialSliceEnvelope q q.continuous j)) :
    Summable (opticalAxialSliceCommEnvelope a q) := by
  have hFirst : Summable (fun j : ℤ => |(j:ℝ)| * axialSliceEnvelope a a.continuous j) :=
    ha.of_nonneg_of_le
      (fun j => mul_nonneg (abs_nonneg _) (axialSliceEnvelope_nonneg a a.continuous j))
      (fun j => mul_le_mul_of_nonneg_right (by
        unfold oppositeLagWeight
        nlinarith only [sq_nonneg (|(j:ℝ)|-1),sq_abs (j:ℝ)]) (axialSliceEnvelope_nonneg a a.continuous j))
  have hZero : Summable (fun j => axialSliceEnvelope q q.continuous j) :=
    hq.of_nonneg_of_le (axialSliceEnvelope_nonneg q q.continuous) (fun j => by
      have hw : 1 ≤ oppositeLagWeight 1 j := by unfold oppositeLagWeight; nlinarith only [sq_nonneg (j:ℝ)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (axialSliceEnvelope_nonneg q q.continuous j))
  change Summable (fun j : ℤ => (4*Real.pi*|(j:ℝ)|)*axialSliceEnvelope a a.continuous j +
    2*axialSliceEnvelope q q.continuous j)
  simpa only [mul_assoc] using (hFirst.mul_left (4*Real.pi)).add (hZero.mul_left 2)

theorem exists_opticalAxialSliceCommOperator (a q : C(Cell,ℝ)) (y : TransverseCell)
    (hS : Summable (opticalAxialSliceCommEnvelope a q)) :
    ∃ T : OpticalAxialCoefficients →L[ℂ] OpticalAxialCoefficients,
      ‖T‖ ≤ ∑' j, opticalAxialSliceCommEnvelope a q j ∧
      ∀ f n, T f n = ∑' m, opticalAxialSliceCommMatrix a q y n m*f m := by
  apply exists_opticalAxialMatrix_operator _ (opticalAxialSliceCommEnvelope a q)
    (opticalAxialSliceCommEnvelope_nonneg a q) hS
  intro n j
  have h := opticalAxialSliceCommMatrix_norm_le a q y n (n-j)
  rw [show n-(n-j)=j by omega] at h
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (axialSliceFourierCoeff_norm_le_envelope a a.continuous y j) (by positivity)
  · exact mul_le_mul_of_nonneg_left (axialSliceFourierCoeff_norm_le_envelope q q.continuous y j) (by norm_num)

end PeriodicAcoustic.Class71

