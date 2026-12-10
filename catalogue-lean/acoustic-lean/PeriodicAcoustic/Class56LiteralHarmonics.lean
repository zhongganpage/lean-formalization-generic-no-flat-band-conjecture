import PeriodicAcoustic.Class49
import PeriodicAcoustic.Class48FrozenProfile

/-! The exact transverse envelopes of the first two axial harmonics
at the fixed coefficient appearing in the Class 56 reference. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The axial average of the fixed coefficient. -/
def axialAverage (y : TransverseCell) : ℝ :=
  1+(3/5)*(1-(fourier 1 (y 0)).re)+
    (1/20)*(1-(fourier 1 (y 0)*fourier 1 (y 1)).re)

/-- The exact first axial harmonic of the fixed coefficient. -/
def firstAxialHarmonic (y : TransverseCell) : ℂ :=
  ((1-(fourier 1 (y 0)).re : ℝ) : ℂ) *
    ((3/20:ℂ)*fourier 1 (y 0) -
      (Complex.I/10)*(fourier 1 (y 0)*fourier 1 (y 1)))

/-- The exact dominant second axial harmonic. -/
def secondAxialHarmonic (y : TransverseCell) : ℂ :=
  (49/100:ℂ)*fourier 1 (y 1)

private theorem mFourier_g_split (n q r : ℤ) (x : Cell) :
    mFourier (g n q r) x = fourier n (x 0)*fourier q (x 1)*fourier r (x 2) := by
  simp [mFourier,Fin.prod_univ_three,g,fourier_apply,mul_assoc]

theorem alpha_eq_twoHarmonicProfile :
    alpha = Class48.twoHarmonicProfile axialAverage firstAxialHarmonic secondAxialHarmonic := by
  funext x
  have h1 : transversePoint x 0 = x 1 := rfl
  have h2 : transversePoint x 1 = x 2 := rfl
  simp only [alpha,cosine,sine,mFourier_g_split,fourier_zero,one_mul,mul_one,
    Class48.twoHarmonicProfile,axialAverage,firstAxialHarmonic,secondAxialHarmonic,h1,h2]
  norm_num [Complex.ofReal_sub,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.div_re,Complex.div_im,Complex.sub_re,Complex.sub_im,Complex.normSq_apply]
  ring

theorem axialSliceFourierCoeff_alpha_explicit (y : TransverseCell) (n : ℤ) :
    axialSliceFourierCoeff alpha y n =
      (if n = 0 then (axialAverage y:ℂ) else 0)+
      (if n = 1 then firstAxialHarmonic y else 0)+
      (if n = -1 then conj (firstAxialHarmonic y) else 0)+
      (if n = 2 then secondAxialHarmonic y else 0)+
      (if n = -2 then conj (secondAxialHarmonic y) else 0) := by
  rw [alpha_eq_twoHarmonicProfile,Class48.axialSliceFourierCoeff_twoHarmonicProfile]

private theorem fourier_norm_eq_one (n : ℤ) (t : UnitAddCircle) :
    ‖(fourier n t : ℂ)‖ = 1 := by
  rw [fourier_apply,Circle.norm_coe]

theorem axialAverage_bounds (y : TransverseCell) :
    1 ≤ axialAverage y ∧ axialAverage y ≤ 23/10 := by
  have hA := Complex.abs_re_le_norm (fourier 1 (y 0))
  have hB := Complex.abs_re_le_norm (fourier 1 (y 0)*fourier 1 (y 1))
  rw [fourier_norm_eq_one] at hA
  rw [norm_mul,fourier_norm_eq_one,fourier_norm_eq_one,one_mul] at hB
  unfold axialAverage
  constructor <;> linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hB).1,(abs_le.mp hB).2]

theorem firstAxialHarmonic_norm_le (y : TransverseCell) : ‖firstAxialHarmonic y‖ ≤ 1/2 := by
  have h := Complex.abs_re_le_norm (fourier 1 (y 0))
  rw [fourier_norm_eq_one] at h
  have hWeight : ‖((1-(fourier 1 (y 0)).re : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).2],by linarith only [(abs_le.mp h).1]⟩
  have hBracket :
      ‖(3/20:ℂ)*fourier 1 (y 0)-(Complex.I/10)*(fourier 1 (y 0)*fourier 1 (y 1))‖ ≤ 1/4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,fourier_norm_eq_one,fourier_norm_eq_one,
      norm_div,norm_div,Complex.norm_I]
    norm_num
  unfold firstAxialHarmonic
  rw [norm_mul]
  have hProduct := mul_le_mul hWeight hBracket (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  norm_num at hProduct ⊢
  exact hProduct

theorem secondAxialHarmonic_norm (y : TransverseCell) :
    ‖secondAxialHarmonic y‖ = 49/100 := by
  unfold secondAxialHarmonic
  rw [norm_mul,fourier_norm_eq_one,mul_one,norm_div]
  norm_num

/-- The six explicitly supported coefficients of the first axial harmonic. -/
def firstAxialHarmonicTerms : Fin 6 → (Fin 2 → ℤ) × ℂ :=
  ![(![1,0],3/20),(![0,0],-3/40),(![2,0],-3/40),
    (![1,1],-Complex.I/10),(![0,1],Complex.I/20),(![2,1],Complex.I/20)]

private theorem mFourier_pair_split (q r : ℤ) (y : TransverseCell) :
    mFourier (![q,r] : Fin 2 → ℤ) y = fourier q (y 0)*fourier r (y 1) := by
  simp [mFourier,Fin.prod_univ_two,fourier_apply]

theorem firstAxialHarmonic_eq_finite_fourier (y : TransverseCell) :
    firstAxialHarmonic y = ∑ j : Fin 6,
      (firstAxialHarmonicTerms j).2*mFourier (firstAxialHarmonicTerms j).1 y := by
  have hRe : (((fourier 1 (y 0)).re : ℝ) : ℂ) =
      (fourier 1 (y 0)+fourier (-1) (y 0))/2 := by
    rw [Complex.re_eq_add_conj,fourier_neg]
  have hOne : (fourier (-1) (y 0) : ℂ)*fourier 1 (y 0) = 1 := by
    rw [← fourier_add,neg_add_cancel,fourier_zero]
  have hTwo : (fourier 1 (y 0) : ℂ)*fourier 1 (y 0) = fourier 2 (y 0) := by
    rw [← fourier_add]
    norm_num
  simp only [firstAxialHarmonic,Complex.ofReal_sub,Complex.ofReal_one,hRe,
    Fin.sum_univ_succ,firstAxialHarmonicTerms,Matrix.cons_val_zero,
    Matrix.cons_val_succ,mFourier_pair_split,fourier_zero,one_mul,mul_one]
  calc
    _ = ((3/20:ℂ)*fourier 1 (y 0)-(Complex.I/10)*(fourier 1 (y 0)*fourier 1 (y 1))) -
        (3/40:ℂ)*((fourier 1 (y 0):ℂ)*fourier 1 (y 0)) -
        (3/40:ℂ)*((fourier (-1) (y 0):ℂ)*fourier 1 (y 0)) +
        (Complex.I/20)*(((fourier 1 (y 0):ℂ)*fourier 1 (y 0))*fourier 1 (y 1)) +
        (Complex.I/20)*(((fourier (-1) (y 0):ℂ)*fourier 1 (y 0))*fourier 1 (y 1)) := by ring
    _ = _ := by rw [hOne,hTwo]; ring

private theorem integral_transverse_character (n : Fin 2 → ℤ) :
    (∫ y : TransverseCell, mFourier n y) = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) 0 n
  simpa only [ContinuousMap.inner_toLp,mFourierLp,← mFourier_neg,neg_zero,mFourier_zero,
    ContinuousMap.one_apply,map_one,mul_one,one_mul,eq_comm] using h

/-- The mean restored on the three adjacent axial links is exactly -3/40. -/
theorem integral_firstAxialHarmonic : (∫ y : TransverseCell, firstAxialHarmonic y) = (-3/40:ℂ) := by
  simp_rw [firstAxialHarmonic_eq_finite_fourier]
  rw [integral_finsetSum _ (fun j _ => ((mFourier (firstAxialHarmonicTerms j).1).continuous.const_mul
    (firstAxialHarmonicTerms j).2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h0 : ∀ j : Fin 6, (firstAxialHarmonicTerms j).1 = 0 ↔ j = 1 := by
    intro j
    fin_cases j <;> decide +kernel
  simp_rw [integral_const_mul,integral_transverse_character,h0]
  rw [Finset.sum_eq_single (1 : Fin 6)]
  · norm_num [firstAxialHarmonicTerms]
  · intro j _ hj
    simp [hj]
  · simp

end PeriodicAcoustic.Class56
