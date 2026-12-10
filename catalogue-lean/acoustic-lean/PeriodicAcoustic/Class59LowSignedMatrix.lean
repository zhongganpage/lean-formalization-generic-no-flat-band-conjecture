import PeriodicAcoustic.Class59RetainedStencilData
import PeriodicAcoustic.Class59Arithmetic

/-! The literal low-disk charge is obtained by retaining the positive
squares and charging the center crossings to their incident rows. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class59

private def momentumQ (n : ℤ) : ℚ := (n : ℚ)+1/2
private def signQ (n : ℤ) : ℚ := if 0 ≤ n then 1 else -1

private theorem signedMomentumGaussian_eq (n m : ℤ) :
    GaussianRat.toComplex (signedMomentumGaussian n m) = signedMomentumFactor n m := by
  have hExpr : signedMomentumGaussian n m =
      if signQ m = signQ n then ⟨signQ n*(momentumQ n+momentumQ m),0⟩
      else ⟨0,signQ n*((7/10)^2-momentumQ n*momentumQ m)/(7/10)⟩ := rfl
  have hSign (n : ℤ) : (signQ n : ℝ) = axialSign n := by
    unfold signQ axialSign
    split <;> norm_num
  have hMomentum (n : ℤ) : (momentumQ n : ℝ) = axialMomentumReal n := by
    simp [momentumQ,axialMomentumReal]
  rw [hExpr]
  split
  · rename_i hs
    have he : axialSign m = axialSign n := by rw [← hSign n,← hSign m]; exact_mod_cast hs
    rw [signedMomentumFactor_same_sign n m he]
    change GaussianRat.toComplex (QuadraticAlgebra.C _) = _
    rw [GaussianRat.toComplex_real]
    apply congrArg Complex.ofReal
    push_cast
    rw [hSign,hMomentum,hMomentum]
  · rename_i hs
    have he : axialSign m = -axialSign n := by
      by_cases hn : 0 ≤ n <;> by_cases hm : 0 ≤ m <;> simp [signQ,axialSign,hm,hn] at hs ⊢
    rw [signedMomentumFactor_opposite_sign n m he]
    apply Complex.ext
    · simp only [GaussianRat.toComplex_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,Rat.cast_zero]
    · simp only [GaussianRat.toComplex_eq,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero]
      push_cast
      rw [hSign,hMomentum,hMomentum]
      norm_num [theta]

private def gaussianMagnitudeBound (z : GaussianRat) : ℚ := |z.re|+|z.im|

private theorem gaussianMagnitudeBound_nonneg (z : GaussianRat) : 0 ≤ gaussianMagnitudeBound z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem norm_toComplex_le_gaussianMagnitudeBound (z : GaussianRat) :
    ‖GaussianRat.toComplex z‖ ≤ (gaussianMagnitudeBound z : ℝ) := by
  have h : GaussianRat.toComplex z = (z.re : ℂ)+(z.im : ℂ)*Complex.I := by
    apply Complex.ext <;>
      simp [GaussianRat.toComplex_eq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [gaussianMagnitudeBound,norm_mul,Complex.norm_I,← Complex.ofReal_ratCast,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Rat.cast_add,Rat.cast_abs]

private def axialHarmonicCap (r : ℤ) : ℚ :=
  if r = 1 ∨ r = -1 then 1/2 else if r = 2 ∨ r = -2 then 49/100 else 0

private theorem axialHarmonicCap_nonneg (r : ℤ) : 0 ≤ axialHarmonicCap r := by
  unfold axialHarmonicCap
  split_ifs <;> norm_num

private theorem axialSliceFourierCoeff_norm_le (r : ℤ) (hr : r ≠ 0)
    (y : Class43.TransverseCell) :
    ‖Class37.axialSliceFourierCoeff Class49.alpha y r‖ ≤ (axialHarmonicCap r : ℝ) := by
  rw [Class56.axialSliceFourierCoeff_alpha_explicit]
  by_cases h₁ : r = 1
  · subst r
    simpa [axialHarmonicCap] using Class56.firstAxialHarmonic_norm_le y
  · by_cases h₂ : r = -1
    · subst r
      simpa [axialHarmonicCap] using Class56.firstAxialHarmonic_norm_le y
    · by_cases h₃ : r = 2
      · subst r
        simpa [axialHarmonicCap] using (Class56.secondAxialHarmonic_norm y).le
      · by_cases h₄ : r = -2
        · subst r
          simpa [axialHarmonicCap] using (Class56.secondAxialHarmonic_norm y).le
        · simp [axialHarmonicCap,hr,h₁,h₂,h₃,h₄]

def retainedCenterCharge (i j : RetainedRow) : ℚ :=
  if i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0) then
    gaussianMagnitudeBound (signedMomentumGaussian (retainedLabel i) (retainedLabel j)) *
      axialHarmonicCap (retainedLabel i-retainedLabel j)
  else 0

private theorem retainedCenterCharge_nonneg (i j : RetainedRow) : 0 ≤ retainedCenterCharge i j := by
  unfold retainedCenterCharge
  split
  · exact mul_nonneg (gaussianMagnitudeBound_nonneg _) (axialHarmonicCap_nonneg _)
  · exact le_rfl

private theorem retainedCenterCharge_symm (i j : RetainedRow) :
    retainedCenterCharge i j = retainedCenterCharge j i := by
  have h : ∀ i j : RetainedRow, retainedCenterCharge i j = retainedCenterCharge j i := by
    decide +kernel
  exact h i j

theorem retainedCenterCharge_row_le (i : RetainedRow) :
    ∑ j : RetainedRow, retainedCenterCharge i j ≤ nu i.1 := by
  have h : ∀ i : RetainedRow, ∑ j : RetainedRow, retainedCenterCharge i j ≤ nu i.1 := by
    decide +kernel
  exact h i

theorem norm_retainedCenterEntries_le (y : Class43.TransverseCell) (i j : RetainedRow) :
    ‖retainedCenterEntries y i j‖ ≤ (retainedCenterCharge i j : ℝ) := by
  unfold retainedCenterEntries retainedCenterCharge
  split
  · rename_i h
    have hinj : Function.Injective retainedLabel := by
      have ht : ∀ a b : RetainedRow, retainedLabel a = retainedLabel b → a = b := by decide +kernel
      exact fun _ _ h => ht _ _ h
    have hlag : retainedLabel i-retainedLabel j ≠ 0 :=
      sub_ne_zero.mpr (fun he => h.1 (hinj he))
    rw [norm_mul,Rat.cast_mul,← signedMomentumGaussian_eq]
    exact mul_le_mul (norm_toComplex_le_gaussianMagnitudeBound _)
      (axialSliceFourierCoeff_norm_le _ hlag y) (norm_nonneg _)
      (by exact_mod_cast gaussianMagnitudeBound_nonneg (signedMomentumGaussian (retainedLabel i) (retainedLabel j)))
  · simp

private theorem charge_lower (y : Class43.TransverseCell) (v : RetainedRow → ℂ) (i j : RetainedRow) :
    -((retainedCenterCharge i j : ℝ)*(‖v i‖^2+‖v j‖^2)/2) ≤
      (conj (v i)*retainedCenterEntries y i j*v j).re := by
  let C : ℝ := retainedCenterCharge i j
  have hC : 0 ≤ C := by dsimp only [C]; exact_mod_cast retainedCenterCharge_nonneg i j
  have hn := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_retainedCenterEntries_le y i j) (norm_nonneg (v i)))
    (norm_nonneg (v j))
  have hh := (abs_le.mp (Complex.abs_re_le_norm (conj (v i)*retainedCenterEntries y i j*v j))).1
  rw [norm_mul,norm_mul,Complex.norm_conj] at hh
  have hAM := mul_nonneg hC (sq_nonneg (‖v i‖-‖v j‖))
  change -(C*(‖v i‖^2+‖v j‖^2)/2) ≤ _
  nlinarith only [hAM,hh,hn]

private theorem retainedCenterPairing_lower (y : Class43.TransverseCell) (v : RetainedRow → ℂ) :
    -(∑ i, (nu i.1 : ℝ)*‖v i‖^2) ≤ (star v ⬝ᵥ (retainedCenterEntries y *ᵥ v)).re := by
  let c (i j : RetainedRow) := (retainedCenterCharge i j : ℝ)
  let s (i : RetainedRow) := ‖v i‖^2
  have hRow (i : RetainedRow) : ∑ j : RetainedRow, c i j ≤ (nu i.1 : ℝ) := by
    change ∑ j : RetainedRow, (retainedCenterCharge i j : ℝ) ≤ (nu i.1 : ℝ)
    exact_mod_cast retainedCenterCharge_row_le i
  have hSym (i j : RetainedRow) : c i j = c j i :=
    congrArg (fun x : ℚ => (x : ℝ)) (retainedCenterCharge_symm i j)
  have hSum :
      (∑ i, ∑ j, - (c i j*(s i+s j)/2)) = -(∑ i, (∑ j, c i j)*s i) := by
    have hFlip : (∑ i, ∑ j, c i j*s j) = ∑ i, ∑ j, c i j*s i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hSym j i]
    calc
      _ = -(((∑ i, ∑ j, c i j*s i) + (∑ i, ∑ j, c i j*s j))/2) := by
        rw [← Finset.sum_add_distrib,Finset.sum_div]
        simp only [Finset.sum_neg_distrib,Finset.sum_div,mul_add,← Finset.sum_add_distrib]
      _ = _ := by
        rw [hFlip]
        simp only [Finset.sum_mul]
        ring
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Complex.star_def,Finset.mul_sum,Complex.re_sum]
  calc
    _ ≤ -(∑ i, (∑ j, c i j)*s i) := neg_le_neg (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _)))
    _ = ∑ i, ∑ j, - (c i j*(s i+s j)/2) := hSum.symm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
      simpa only [mul_assoc] using charge_lower y v i j))

private theorem retainedDiagonal_nonneg (y : Class43.TransverseCell) (i : RetainedRow) :
    0 ≤ retainedDiagonal y i := by
  have hchar (j : Fin 2) : ‖(fourier 1 (y j) : ℂ)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have h₁ := (Complex.abs_re_le_norm (fourier 1 (y 0))).trans_eq (hchar 0)
  have h₂ := Complex.abs_re_le_norm (fourier 1 (y 0)*fourier 1 (y 1))
  rw [norm_mul,hchar,hchar,one_mul] at h₂
  have hB : 0 ≤ signedBaseline y := by
    unfold signedBaseline axialCosineLoss diagonalCosineLoss
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]
  unfold retainedDiagonal
  split
  · exact zero_le_one.trans (Class56.axialAverage_bounds y).1
  · positivity

set_option maxHeartbeats 1000000 in
/-- Pointwise lower bound for the exact retained matrix, with the literal
four pair charges of the Class 59 low disk. -/
theorem retainedSignedMatrix_quadratic_ge_neg (y : Class43.TransverseCell) (v : RetainedRow → ℂ) :
    -(∑ i, (nu i.1 : ℝ)*‖v i‖^2) ≤ (star v ⬝ᵥ (retainedSignedMatrix y *ᵥ v)).re := by
  have hDiag : 0 ≤ (star v ⬝ᵥ (diagonal (fun i => (retainedDiagonal y i : ℂ))*ᵥ v)).re := by
    simp only [Matrix.mulVec_diagonal,dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    have he : conj (v i)*((retainedDiagonal y i : ℂ)*v i) =
        (retainedDiagonal y i : ℂ)*(v i*conj (v i)) := by ring
    rw [he,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg (retainedDiagonal_nonneg y i) (sq_nonneg _)
  have hGram : 0 ≤ (star v ⬝ᵥ ((∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareGram a out y) *ᵥ v)).re := by
    have dotSum {ι : Type} [Fintype ι] (f : ι → RetainedRow → ℂ) :
        star v ⬝ᵥ (∑ i, f i) = ∑ i, star v ⬝ᵥ f i := by
      simp only [dotProduct,Finset.sum_apply,Finset.mul_sum]
      exact Finset.sum_comm
    simp only [Matrix.sum_mulVec]
    rw [dotSum (fun a : Fin 3 => ∑ out : RetainedRow, retainedSquareGram a out y *ᵥ v)]
    simp_rw [fun a : Fin 3 => dotSum (fun out : RetainedRow => retainedSquareGram a out y *ᵥ v)]
    simp only [Complex.re_sum,retainedSquareGram_quadratic,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun out _ =>
      mul_nonneg (retainedSquareWeight_nonneg a out y) (sq_nonneg _)))
  have hCn := retainedCenterPairing_lower y v
  simp only [retainedSignedMatrix,Matrix.add_mulVec,dotProduct_add,Complex.add_re]
  linarith only [hDiag,hGram,hCn]

end PeriodicAcoustic.Class59
