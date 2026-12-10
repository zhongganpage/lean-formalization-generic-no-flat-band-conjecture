import PeriodicAcoustic.Class31OpticalFourier
import PeriodicAcoustic.WeakFibre

/-! The literal Class 45 trigonometric tensor has a common positive
floor at every pair of fast rates and every fixed real tilt. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class45

open Class31

/-- The axial coefficient in the literal example. -/
def exampleAxialProfile (N M : ℕ) (k : ℤ) (x : Cell) : ℝ :=
  (3+(mFourier ![(2:ℤ),0,0] x).re) *
    (2+(1/4)*(mFourier ![(0:ℤ),0,1] x).re+(1/2)*(mFourier ![(0:ℤ),0,(M:ℤ)] x).re) +
  (1/2)*(mFourier ![(0:ℤ),0,1] x).im*(mFourier ![(1:ℤ),(N:ℤ),k] x).re *
    (1+(1/5)*(mFourier ![(0:ℤ),0,(M:ℤ)] x).re)

/-- The tensor with constant tilt, unit last conductivity and
perpendicular conductivity 2+cos(2πz). -/
def exampleField (c : ℝ) (N M : ℕ) (k : ℤ) : Field :=
  fun x i j => !![exampleAxialProfile N M k x,0,0;
    0,c^2+2+(mFourier ![(0:ℤ),0,1] x).re,c;
    0,c,1] i j

private theorem realCharacter_abs_le_one (n : Index) (x : Cell) : |(mFourier n x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (((mFourier n).norm_coe_le_norm x).trans_eq mFourier_norm)

private theorem imagCharacter_abs_le_one (n : Index) (x : Cell) : |(mFourier n x).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (((mFourier n).norm_coe_le_norm x).trans_eq mFourier_norm)

/-- The uniform axial floor is 5/2 minus the modulation bound 3/5. -/
theorem exampleAxialProfile_floor (N M : ℕ) (k : ℤ) (x : Cell) :
    (19/10 : ℝ) ≤ exampleAxialProfile N M k x := by
  let a := (mFourier ![(2:ℤ),0,0] x).re
  let b := (mFourier ![(0:ℤ),0,1] x).re
  let g := (mFourier ![(0:ℤ),0,(M:ℤ)] x).re
  let s := (mFourier ![(0:ℤ),0,1] x).im
  let v := (mFourier ![(1:ℤ),(N:ℤ),k] x).re
  have ha : (2:ℝ) ≤ 3+a := by
    linarith only [(abs_le.mp (realCharacter_abs_le_one _ x : |a| ≤ 1)).1]
  have hb : (5/4:ℝ) ≤ 2+(1/4)*b+(1/2)*g := by
    linarith only [(abs_le.mp (realCharacter_abs_le_one _ x : |b| ≤ 1)).1,
      (abs_le.mp (realCharacter_abs_le_one _ x : |g| ≤ 1)).1]
  have hBase := mul_le_mul ha hb (by norm_num : 0 ≤ (5/4:ℝ)) (by linarith : 0 ≤ 3+a)
  have hg : |1+(1/5)*g| ≤ 6/5 := by
    have hg := abs_le.mp (realCharacter_abs_le_one _ x : |g| ≤ 1)
    exact abs_le.mpr ⟨by linarith only [hg.1],by linarith only [hg.2]⟩
  have hsv : |s*v| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (imagCharacter_abs_le_one _ x) (abs_nonneg _) (realCharacter_abs_le_one _ x)
  have hmod : |(1/2)*s*v*(1+(1/5)*g)| ≤ 3/5 := by
    rw [show (1/2)*s*v*(1+(1/5)*g) = (1/2)*(s*v)*(1+(1/5)*g) by ring,
      abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    calc
      _ ≤ ((1/2)*1)*(6/5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsv (by norm_num)) hg (abs_nonneg _) (by positivity)
      _ = _ := by norm_num
  change (19/10:ℝ) ≤ (3+a)*(2+(1/4)*b+(1/2)*g)+(1/2)*s*v*(1+(1/5)*g)
  linarith only [hBase,(abs_le.mp hmod).1]

/-- The literal matrix has finite Fourier support for every pair of rates. -/
theorem exampleField_finiteRealFourier (c : ℝ) (N M : ℕ) (k : ℤ) (i j : Fin 3) :
    FiniteRealFourier (fun x => exampleField c N M k x i j) := by
  have hAx : FiniteRealFourier (exampleAxialProfile N M k) :=
    (((FiniteRealFourier.const 3).add (FiniteRealFourier.cosMode _)).mul
      (((FiniteRealFourier.const 2).add ((FiniteRealFourier.const (1/4)).mul
        (FiniteRealFourier.cosMode _))).add ((FiniteRealFourier.const (1/2)).mul
          (FiniteRealFourier.cosMode _)))).add
      ((((FiniteRealFourier.const (1/2)).mul (FiniteRealFourier.sinMode _)).mul
        (FiniteRealFourier.cosMode _)).mul
          ((FiniteRealFourier.const 1).add ((FiniteRealFourier.const (1/5)).mul
            (FiniteRealFourier.cosMode _))))
  fin_cases i <;> fin_cases j
  · exact hAx
  · exact FiniteRealFourier.const 0
  · exact FiniteRealFourier.const 0
  · exact FiniteRealFourier.const 0
  · exact ((FiniteRealFourier.const (c^2)).add (FiniteRealFourier.const 2)).add
      (FiniteRealFourier.cosMode _)
  · exact FiniteRealFourier.const c
  · exact FiniteRealFourier.const 0
  · exact FiniteRealFourier.const c
  · exact FiniteRealFourier.const 1

/-- The tensor has an ellipticity floor depending only on the fixed tilt. -/
theorem exampleField_elliptic (c : ℝ) (N M : ℕ) (k : ℤ) :
    RealElliptic (exampleField c N M k) (1/(2*(1+c^2))) := by
  intro x v
  let B := 2+(mFourier ![(0:ℤ),0,1] x).re
  let C := 2*(1+c^2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 1 ≤ exampleAxialProfile N M k x :=
    (by norm_num : (1:ℝ) ≤ 19/10).trans (exampleAxialProfile_floor N M k x)
  have hB : 1 ≤ B := by
    change (1:ℝ) ≤ 2+(mFourier ![(0:ℤ),0,1] x).re
    linarith only [(abs_le.mp (realCharacter_abs_le_one _ x :
      |(mFourier ![(0:ℤ),0,1] x).re| ≤ 1)).1]
  have hsum :
      ∑ i, ∑ j, exampleField c N M k x i j*(v i*v j) =
        exampleAxialProfile N M k x*(v 0)^2+B*(v 1)^2+(v 2+c*v 1)^2 := by
    simp [exampleField,Fin.sum_univ_three,Matrix.cons_val_two,B]
    ring
  have hlast : (v 2)^2 ≤ 2*(v 2+c*v 1)^2+2*c^2*(v 1)^2 := by
    nlinarith only [sq_nonneg (v 2+2*c*v 1)]
  have hCap : (v 0)^2+(v 1)^2+(v 2)^2 ≤ C*((v 0)^2+(v 1)^2+(v 2+c*v 1)^2) := by
    have h0 := mul_nonneg (sq_nonneg c) (sq_nonneg (v 0))
    have h1 := sq_nonneg (v 1)
    have h2 := mul_nonneg (sq_nonneg c) (sq_nonneg (v 2+c*v 1))
    dsimp only [C]
    nlinarith only [hlast,h0,h1,h2,sq_nonneg (v 0)]
  rw [hsum,Fin.sum_univ_three]
  change 1/C*((v 0)^2+(v 1)^2+(v 2)^2) ≤ _
  have hLower : (v 0)^2+(v 1)^2+(v 2+c*v 1)^2 ≤
      exampleAxialProfile N M k x*(v 0)^2+B*(v 1)^2+(v 2+c*v 1)^2 := by
    have h0 := mul_le_mul_of_nonneg_right hA (sq_nonneg (v 0))
    have h1 := mul_le_mul_of_nonneg_right hB (sq_nonneg (v 1))
    linarith only [h0,h1]
  rw [one_div,mul_comm (C⁻¹),← div_eq_mul_inv]
  apply (div_le_iff₀ hC).mpr
  exact hCap.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hLower hC.le)

end PeriodicAcoustic.Class45

