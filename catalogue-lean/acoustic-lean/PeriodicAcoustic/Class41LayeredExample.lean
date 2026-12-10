import PeriodicAcoustic.Class31OpticalFourier
import PeriodicAcoustic.Class41FastWindingApproximation

/-! The literal finite Fourier tensor from Class 41. Its positive floor
does not depend on the winding degree. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class41

open Class31

def layeredExampleAxialProfile (N : ℕ) (x : Cell) : ℝ :=
  (3+(mFourier ![(2:ℤ),0,0] x).re)*(2+(1/4)*(mFourier ![(0:ℤ),0,1] x).re) +
    (mFourier ![(0:ℤ),0,1] x).im*(mFourier ![(0:ℤ),(N:ℤ),0] x).im*(mFourier ![(1:ℤ),0,0] x).re +
    (1/3)*(mFourier ![(0:ℤ),0,1] x).re*(mFourier ![(1:ℤ),(N:ℤ),0] x).re

def layeredExampleTransverseProfile (x : Cell) : ℝ :=
  2+(mFourier ![(0:ℤ),0,1] x).re

def layeredExampleField (N : ℕ) : Field := fun x i j =>
  if i = j then ![layeredExampleAxialProfile N x,layeredExampleTransverseProfile x,1] i else 0

private theorem mFourier_on_lift (n : Index) (x : Phase) :
    mFourier n (torusProjection x) =
      Complex.exp (((2*Real.pi*(∑ i, (n i : ℝ)*x i) : ℝ) : ℂ)*Complex.I) := by
  simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem layeredExampleAxialProfile_lift (N : ℕ) (x : Phase) :
    layeredExampleAxialProfile N (torusProjection x) =
      (3+Real.cos (4*Real.pi*x 0))*(2+(1/4)*Real.cos (2*Real.pi*x 2)) +
      Real.sin (2*Real.pi*x 2)*Real.sin (2*Real.pi*((N:ℝ)*x 1))*Real.cos (2*Real.pi*x 0) +
      (1/3)*Real.cos (2*Real.pi*x 2)*Real.cos (2*Real.pi*(x 0+(N:ℝ)*x 1)) := by
  simp only [layeredExampleAxialProfile,mFourier_on_lift,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Fin.sum_univ_three]
  have hv (a b c : ℤ) : (![a,b,c] : Index) 2 = c := rfl
  norm_num [hv]
  ring_nf
  exact Or.inl trivial

theorem layeredExampleTransverseProfile_lift (x : Phase) :
    layeredExampleTransverseProfile (torusProjection x) = 2+Real.cos (2*Real.pi*x 2) := by
  simp only [layeredExampleTransverseProfile,mFourier_on_lift,Complex.exp_ofReal_mul_I_re,Fin.sum_univ_three]
  have hv (a b c : ℤ) : (![a,b,c] : Index) 2 = c := rfl
  norm_num [hv]

private theorem real_character_abs_le_one (n : Index) (x : Cell) : |(mFourier n x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (((mFourier n).norm_coe_le_norm x).trans_eq mFourier_norm)

private theorem imag_character_abs_le_one (n : Index) (x : Cell) : |(mFourier n x).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (((mFourier n).norm_coe_le_norm x).trans_eq mFourier_norm)

/-- The positive floor holds even before restricting to large winding
degrees. -/
theorem layeredExampleAxialProfile_floor (N : ℕ) (x : Cell) :
    (13/6 : ℝ) ≤ layeredExampleAxialProfile N x := by
  let z := mFourier ![(0:ℤ),0,1] x
  let t := mFourier ![(1:ℤ),0,0] x
  let a := mFourier ![(2:ℤ),0,0] x
  let u := mFourier ![(0:ℤ),(N:ℤ),0] x
  let w := mFourier ![(1:ℤ),(N:ℤ),0] x
  have ha : (2:ℝ) ≤ 3+a.re := by
    linarith only [(abs_le.mp (real_character_abs_le_one _ x : |a.re| ≤ 1)).1]
  have hz : (7/4:ℝ) ≤ 2+(1/4)*z.re := by
    linarith only [(abs_le.mp (real_character_abs_le_one _ x : |z.re| ≤ 1)).1]
  have hBase := mul_le_mul ha hz (by norm_num : 0 ≤ (7/4:ℝ)) (by linarith : 0 ≤ 3+a.re)
  have hp : |z.im*u.im*t.re| ≤ 1 := by
    rw [abs_mul,abs_mul]
    exact mul_le_one₀
      (mul_le_one₀ (imag_character_abs_le_one _ x) (abs_nonneg _) (imag_character_abs_le_one _ x))
      (abs_nonneg _) (real_character_abs_le_one _ x)
  have hq : |(1/3)*z.re*w.re| ≤ 1/3 := by
    calc
      _ = (1/3:ℝ)*(|z.re| * |w.re|) := by
        simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/3:ℝ)),mul_assoc]
      _ ≤ (1/3:ℝ)*1 :=
        mul_le_mul_of_nonneg_left (mul_le_one₀ (real_character_abs_le_one _ x)
          (abs_nonneg _) (real_character_abs_le_one _ x)) (by norm_num)
      _ = 1/3 := mul_one _
  change (13/6:ℝ) ≤ (3+a.re)*(2+(1/4)*z.re)+z.im*u.im*t.re+(1/3)*z.re*w.re
  linarith only [hBase,(abs_le.mp hp).1,(abs_le.mp hq).1]

theorem layeredExampleTransverseProfile_floor (x : Cell) : 1 ≤ layeredExampleTransverseProfile x := by
  unfold layeredExampleTransverseProfile
  linarith only [(abs_le.mp (real_character_abs_le_one ![0,0,1] x)).1]

theorem layeredExampleField_elliptic (N : ℕ) : RealElliptic (layeredExampleField N) 1 := by
  intro x v
  have h₀ : 1 ≤ layeredExampleAxialProfile N x := (by norm_num : (1:ℝ) ≤ 13/6).trans
    (layeredExampleAxialProfile_floor N x)
  have hA := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v 0))
  have hB := mul_le_mul_of_nonneg_right (layeredExampleTransverseProfile_floor x) (sq_nonneg (v 1))
  simp [layeredExampleField,Fin.sum_univ_three,← pow_two]
  linarith

/-- The sine envelope in the literal example is not proportional to its
positive transverse coefficient. -/
theorem layeredExample_sineEnvelope_nonproportional :
    ¬ ∃ c : ℝ, ∀ z : ℝ, Real.sin (2*Real.pi*z) = c*(2+Real.cos (2*Real.pi*z)) := by
  rintro ⟨c,h⟩
  have hc : c = 0 := by
    have hzero := h 0
    norm_num at hzero
    linarith
  have hquarter := h (1/4)
  rw [hc,zero_mul,show 2*Real.pi*(1/4) = Real.pi/2 by ring,Real.sin_pi_div_two] at hquarter
  norm_num at hquarter

theorem layeredExampleField_finiteRealFourier (N : ℕ) (i j : Fin 3) :
    FiniteRealFourier (fun x => layeredExampleField N x i j) := by
  have hAx : FiniteRealFourier (layeredExampleAxialProfile N) :=
    ((((FiniteRealFourier.const 3).add (FiniteRealFourier.cosMode _)).mul
      ((FiniteRealFourier.const 2).add ((FiniteRealFourier.const (1/4)).mul (FiniteRealFourier.cosMode _)))).add
      (((FiniteRealFourier.sinMode _).mul (FiniteRealFourier.sinMode _)).mul (FiniteRealFourier.cosMode _))).add
      (((FiniteRealFourier.const (1/3)).mul (FiniteRealFourier.cosMode _)).mul (FiniteRealFourier.cosMode _))
  by_cases h : i = j
  · subst j
    fin_cases i
    · exact hAx
    · exact (FiniteRealFourier.const 2).add (FiniteRealFourier.cosMode _)
    · exact FiniteRealFourier.const 1
  · simpa only [layeredExampleField,ite_eq_right h] using FiniteRealFourier.const 0

end PeriodicAcoustic.Class41
