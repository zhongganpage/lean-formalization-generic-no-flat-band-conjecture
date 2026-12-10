import PeriodicAcoustic.Class49SignMinor
import PeriodicAcoustic.Class48FrozenProfile
import PeriodicAcoustic.Class48SignedRowFactor

/-! The literal Class 49 slice and the choice of a nondegenerate axial
parity sector at an arbitrary real axial phase. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class49

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem mFourier_g_axialCirclePoint_zero (n q r : ℤ) (t : UnitAddCircle) :
    mFourier (g n q r) (axialCirclePoint t 0) = fourier n t := by
  have h₁ (a : UnitAddCircle) (y : TransverseCell) : Fin.cases a y 1 = y 0 := rfl
  have h₂ (a : UnitAddCircle) (y : TransverseCell) : Fin.cases a y 2 = y 1 := rfl
  simp [mFourier,Fin.prod_univ_succ,g,axialCirclePoint,h₁,h₂,fourier_apply]

/-- The actual literal tensor has the frozen axial profile of contrast 99
on the distinguished transverse slice. -/
theorem alpha_axialCirclePoint_zero (t : UnitAddCircle) :
    alpha (axialCirclePoint t 0) = 1+(49/50)*(fourier 2 t : ℂ).re := by
  simp [alpha,cosine,mFourier_g_axialCirclePoint_zero]

/-- Exact Fourier coefficients on that slice, including vanishing of
every odd and higher harmonic. -/
theorem axialSliceFourierCoeff_alpha_zero (j : ℤ) :
    axialSliceFourierCoeff alpha 0 j =
      if j = 0 then 1 else if j = 2 ∨ j = -2 then (49/100 : ℂ) else 0 := by
  let h := Class48.twoHarmonicProfile (fun _ => 1) (fun _ => 0) (fun _ => (49/100 : ℂ))
  have he (t : UnitAddCircle) : alpha (axialCirclePoint t 0) = h (axialCirclePoint t 0) := by
    rw [alpha_axialCirclePoint_zero]
    change 1+(49/50)*(fourier 2 t : ℂ).re =
      1+2*((0:ℂ)*fourier 1 t+(49/100:ℂ)*fourier 2 t).re
    norm_num [Complex.mul_re,Complex.add_re]
    ring
  have hs : axialSliceFourierCoeff alpha 0 j = axialSliceFourierCoeff h 0 j := by
    unfold axialSliceFourierCoeff
    congr 1
    funext t
    exact congrArg Complex.ofReal (he t)
  rw [hs,Class48.axialSliceFourierCoeff_twoHarmonicProfile]
  by_cases h₀ : j = 0
  · subst j
    norm_num
  by_cases h₂ : j = 2
  · subst j
    norm_num
  by_cases hm : j = -2
  · subst j
    norm_num [Complex.conj_ofNat]
  simp [h₀,h₂,hm]

/-- The offset axial momentum in the original Fourier labels. -/
def rawSignMomentum (s : ℝ) (r : ℤ) : ℝ :=
  2*Real.pi*(r : ℝ)+s

/-- The sign used in the raw signed axial pairing. The choice at zero
is immaterial to the parity trial. -/
def rawSignRowSign (s : ℝ) (r : ℤ) : ℝ :=
  if 0 ≤ rawSignMomentum s r then 1 else -1

/-- Each real axial phase admits a parity sector whose first positive
momentum is strictly between zero and one full parity spacing. -/
theorem exists_rawSignParityOffset (s : ℝ) :
    ∃ (r : ℤ) (offset : ℝ), 0 < offset ∧ offset < 1 ∧ rawSignMomentum s r = 4*Real.pi*offset := by
  let z := s/(4*Real.pi)
  let n := ⌊z⌋
  let offset := z-(n : ℝ)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hoffset₀ : 0 ≤ offset := sub_nonneg.mpr (Int.floor_le z)
  have hoffset₁ : offset < 1 := by have h := Int.lt_floor_add_one z; dsimp only [offset,n]; linarith
  by_cases hoffset : 0 < offset
  · refine ⟨-2*n,offset,hoffset,hoffset₁,?_⟩
    unfold rawSignMomentum offset z
    push_cast
    field_simp [hπ.ne']
    all_goals ring
  · have hEq : z = (n : ℝ) := sub_eq_zero.mp (le_antisymm (le_of_not_gt hoffset) hoffset₀)
    have hs : s = 4*Real.pi*(n : ℝ) := by
      have h := (div_eq_iff (by positivity : (4*Real.pi : ℝ) ≠ 0)).mp hEq
      linarith only [h]
    refine ⟨1-2*n,1/2,by norm_num,by norm_num,?_⟩
    unfold rawSignMomentum
    push_cast
    rw [hs]
    ring

/-- A real binary quadratic form with negative determinant has a strictly
negative direction, independent of the signs of its two diagonal terms. -/
theorem exists_negative_binary_quadratic {A B C : ℝ} (h : A*B-C^2 < 0) :
    ∃ x y : ℝ, A*x^2+B*y^2-2*C*x*y < 0 := by
  by_cases hA : A < 0
  · exact ⟨1,0,by simpa using hA⟩
  by_cases hA₀ : A = 0
  · subst A
    have hC : C ≠ 0 := by
      rintro rfl
      norm_num at h
    refine ⟨(B+1)/(2*C),1,?_⟩
    have he : 0*((B+1)/(2*C))^2+B*1^2-2*C*((B+1)/(2*C))*1 = -1 := by
      field_simp [hC]
      all_goals ring
    rw [he]
    norm_num
  · have hApos : 0 < A := lt_of_le_of_ne (le_of_not_gt hA) (Ne.symm hA₀)
    refine ⟨C/A,1,?_⟩
    have he : A*(C/A)^2+B*1^2-2*C*(C/A)*1 = (A*B-C^2)/A := by
      field_simp [hA₀]
      all_goals ring
    rw [he]
    exact div_neg_of_neg_of_pos h hApos

end PeriodicAcoustic.Class49
