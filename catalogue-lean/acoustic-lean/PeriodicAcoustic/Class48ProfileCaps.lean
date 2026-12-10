import PeriodicAcoustic.Class48FrozenProfile

/-! The Class 48 Fourier envelope and positive floor follow from the
same three scalar inequalities for arbitrary transverse coefficients. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class48

open Class37 Class43

/-- The two harmonic caps and mean floor leave the same pointwise
ellipticity margin at every physical point. -/
theorem twoHarmonicProfile_floor
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ)
    (ha : ∀ y, (19/20 : ℝ) ≤ a y) (h₁ : ∀ y, ‖β₁ y‖ ≤ (9/40 : ℝ))
    (h₂ : ∀ y, ‖β₂ y‖ ≤ (11/50 : ℝ)) (x : Cell) :
    (3/50 : ℝ) ≤ twoHarmonicProfile a β₁ β₂ x := by
  let y := transversePoint x
  let u := β₁ y*fourier 1 (x 0)+β₂ y*fourier 2 (x 0)
  have hnorm (n : ℤ) : ‖(fourier n (x 0) : ℂ)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have hu : ‖u‖ ≤ 9/40+11/50 := by
    calc
      _ ≤ ‖β₁ y*fourier 1 (x 0)‖+‖β₂ y*fourier 2 (x 0)‖ := norm_add_le _ _
      _ = ‖β₁ y‖+‖β₂ y‖ := by simp only [norm_mul,hnorm,mul_one]
      _ ≤ _ := add_le_add (h₁ y) (h₂ y)
  have hre := (abs_le.mp ((Complex.abs_re_le_norm u).trans hu)).1
  change (3/50 : ℝ) ≤ a y+2*u.re
  linarith only [ha y,hre]

/-- Exact slice bounds at the five retained axial indices and vanishing
on every higher lag. -/
theorem twoHarmonicProfile_axialSlice_fourier_caps
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ)
    (ha : ∀ y, (19/20 : ℝ) ≤ a y) (h₁ : ∀ y, ‖β₁ y‖ ≤ (9/40 : ℝ))
    (h₂ : ∀ y, ‖β₂ y‖ ≤ (11/50 : ℝ)) (y : TransverseCell) (n : ℤ) :
    ((19/20:ℝ) ≤ (axialSliceFourierCoeff (twoHarmonicProfile a β₁ β₂) y 0).re) ∧
    (|n| = 1 → ‖axialSliceFourierCoeff (twoHarmonicProfile a β₁ β₂) y n‖ ≤ (9/40:ℝ)) ∧
    (|n| = 2 → ‖axialSliceFourierCoeff (twoHarmonicProfile a β₁ β₂) y n‖ ≤ (11/50:ℝ)) ∧
    (2 < |n| → axialSliceFourierCoeff (twoHarmonicProfile a β₁ β₂) y n = 0) := by
  simp only [axialSliceFourierCoeff_twoHarmonicProfile]
  refine ⟨by simpa using ha y,?_,?_,?_⟩
  · intro hn
    rcases abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp hn with rfl | rfl <;> simpa using h₁ y
  · intro hn
    rcases abs_eq (by decide : (0:ℤ) ≤ 2) |>.mp hn with rfl | rfl <;> simpa using h₂ y
  · intro hn
    have h0 : n ≠ 0 := by rintro rfl; norm_num at hn
    have h1 : n ≠ 1 := by rintro rfl; norm_num at hn
    have h₁n : n ≠ -1 := by rintro rfl; norm_num at hn
    have h2 : n ≠ 2 := by rintro rfl; norm_num at hn
    have h₂n : n ≠ -2 := by rintro rfl; norm_num at hn
    simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right h₁n,ite_eq_right h2,ite_eq_right h₂n,add_zero]

/-- Common positive scaling multiplies the physical axial profile. -/
theorem twoHarmonicProfile_scale (R : ℝ)
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ) :
    twoHarmonicProfile (fun y => R*a y) (fun y => (R:ℂ)*β₁ y) (fun y => (R:ℂ)*β₂ y) =
      fun x => R*twoHarmonicProfile a β₁ β₂ x := by
  funext x
  simp only [twoHarmonicProfile,Complex.add_re,mul_assoc,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

end PeriodicAcoustic.Class48
