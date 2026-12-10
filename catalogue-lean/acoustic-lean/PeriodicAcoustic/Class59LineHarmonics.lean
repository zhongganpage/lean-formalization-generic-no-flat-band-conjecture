import PeriodicAcoustic.Class59LineAverage
import PeriodicAcoustic.Class56LiteralHarmonics

/-! Literal Fourier restrictions of the axial harmonics used in the four
Class 59 line comparisons. -/

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class59

open Class37 Class43 Class49 Class56

noncomputable section

/-- Select transverse frequencies parallel to the given source direction. -/
def lineKeeps (i : Fin 5) (q : TransverseMode) : Prop :=
  resonantShift i 0 * q 1 - resonantShift i 1 * q 0 = 0

instance (i : Fin 5) (q : TransverseMode) : Decidable (lineKeeps i q) :=
  inferInstanceAs (Decidable (_ = (0 : ℤ)))

theorem lineKeeps_twice_horizontal (q : TransverseMode) :
    lineKeeps 1 q ↔ lineKeeps 0 q := by
  change 2 * q 1 - 0 * q 0 = 0 ↔ 1 * q 1 - 0 * q 0 = 0
  omega

def firstOnLine (i : Fin 5) (y : TransverseCell) : ℂ :=
  ∑ j : Fin 6, if lineKeeps i (firstAxialHarmonicTerms j).1 then
    (firstAxialHarmonicTerms j).2 * mFourier (firstAxialHarmonicTerms j).1 y else 0

def secondOnLine (i : Fin 5) (y : TransverseCell) : ℂ :=
  if lineKeeps i ![0,1] then secondAxialHarmonic y else 0

theorem firstOnLine_twice_horizontal (y : TransverseCell) :
    firstOnLine 1 y = firstOnLine 0 y := by
  simp only [firstOnLine, lineKeeps_twice_horizontal]

private theorem mFourier_pair (a b : ℤ) (y : TransverseCell) :
    mFourier (![a,b] : TransverseMode) y = fourier a (y 0) * fourier b (y 1) := by
  simp [mFourier, Fin.prod_univ_two, fourier_apply]

private theorem char_norm (n : ℤ) (t : UnitAddCircle) :
    ‖(fourier n t : ℂ)‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private theorem first_vertical_indices (j : Fin 6) :
    lineKeeps 4 (firstAxialHarmonicTerms j).1 ↔ j = 1 ∨ j = 4 := by
  fin_cases j <;> decide +kernel

private theorem first_diagonal_indices (j : Fin 6) :
    lineKeeps 2 (firstAxialHarmonicTerms j).1 ↔ j = 1 ∨ j = 3 := by
  fin_cases j <;> decide +kernel

private theorem first_oblique_indices (j : Fin 6) :
    lineKeeps 3 (firstAxialHarmonicTerms j).1 ↔ j = 1 ∨ j = 5 := by
  fin_cases j <;> decide +kernel

private theorem firstTerm0 : firstAxialHarmonicTerms 0 = (![1,0], (3/20 : ℂ)) := rfl
private theorem firstTerm1 : firstAxialHarmonicTerms 1 = (![0,0], (-3/40 : ℂ)) := rfl
private theorem firstTerm2 : firstAxialHarmonicTerms 2 = (![2,0], (-3/40 : ℂ)) := rfl
private theorem firstTerm3 : firstAxialHarmonicTerms 3 = (![1,1], -Complex.I/10) := rfl
private theorem firstTerm4 : firstAxialHarmonicTerms 4 = (![0,1], Complex.I/20) := rfl
private theorem firstTerm5 : firstAxialHarmonicTerms 5 = (![2,1], Complex.I/20) := rfl

attribute [local simp] firstTerm0 firstTerm1 firstTerm2 firstTerm3 firstTerm4 firstTerm5

/-- The five nonconstant first-harmonic terms in detuning table order. -/
def firstTermIndex : Fin 5 → Fin 6 := ![0,2,3,5,4]

theorem firstHarmonicModulus_from_source (q : Fin 5) :
    (firstAxialHarmonicTerms (firstTermIndex q)).1 = resonantShift q ∧
      ‖(firstAxialHarmonicTerms (firstTermIndex q)).2‖ = (firstHarmonicModulus q : ℝ) := by
  fin_cases q <;> refine ⟨rfl, ?_⟩
  · change ‖(3/20 : ℂ)‖ = ((15/100 : ℚ) : ℝ)
    norm_num [norm_div]
  · change ‖(-3/40 : ℂ)‖ = ((75/1000 : ℚ) : ℝ)
    norm_num [norm_div]
  · change ‖-Complex.I/10‖ = ((10/100 : ℚ) : ℝ)
    norm_num [norm_div, Complex.norm_I]
  · change ‖Complex.I/20‖ = ((5/100 : ℚ) : ℝ)
    norm_num [norm_div, Complex.norm_I]
  · change ‖Complex.I/20‖ = ((5/100 : ℚ) : ℝ)
    norm_num [norm_div, Complex.norm_I]

/-- The axial harmonic caps used in the matrix B hold pointwise for
the literal conductivity. -/
theorem axialHarmonic_cap_from_source (y : TransverseCell) (n : ℤ) :
    ‖axialSliceFourierCoeff alpha y n‖ ≤ (axialHarmonicQ n.natAbs : ℝ) := by
  rw [axialSliceFourierCoeff_alpha_explicit]
  by_cases hn₀ : n = 0
  · subst n
    have h := axialAverage_bounds y
    have hn : 0 ≤ axialAverage y := zero_le_one.trans h.1
    norm_num [axialHarmonicQ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    exact h.2
  by_cases hn₁ : n = 1
  · subst n
    norm_num [axialHarmonicQ]
    exact firstAxialHarmonic_norm_le y
  by_cases hn₁' : n = -1
  · subst n
    norm_num [axialHarmonicQ, Complex.norm_conj]
    exact firstAxialHarmonic_norm_le y
  by_cases hn₂ : n = 2
  · subst n
    norm_num [axialHarmonicQ]
    exact (secondAxialHarmonic_norm y).le
  by_cases hn₂' : n = -2
  · subst n
    norm_num [axialHarmonicQ, Complex.norm_conj]
    exact (secondAxialHarmonic_norm y).le
  simp only [hn₀, hn₁, hn₁', hn₂, hn₂', ite_false, add_zero, norm_zero]
  have hn : 0 ≤ axialHarmonicQ n.natAbs := by
    unfold axialHarmonicQ
    split_ifs <;> norm_num
  exact_mod_cast hn

theorem firstOnLine_vertical (y : TransverseCell) :
    firstOnLine 4 y = (-3/40 : ℂ) + (Complex.I/20) * fourier 1 (y 1) := by
  unfold firstOnLine
  simp_rw [first_vertical_indices]
  norm_num [Fin.sum_univ_six, Fin.ext_iff, mFourier_pair, fourier_zero]

theorem firstOnLine_diagonal (y : TransverseCell) :
    firstOnLine 2 y = (-3/40 : ℂ) - (Complex.I/10) * (fourier 1 (y 0) * fourier 1 (y 1)) := by
  unfold firstOnLine
  simp_rw [first_diagonal_indices]
  norm_num [Fin.sum_univ_six, Fin.ext_iff, mFourier_pair, fourier_zero]; ring

theorem firstOnLine_oblique (y : TransverseCell) :
    firstOnLine 3 y = (-3/40 : ℂ) + (Complex.I/20) * (fourier 2 (y 0) * fourier 1 (y 1)) := by
  unfold firstOnLine
  simp_rw [first_oblique_indices]
  norm_num [Fin.sum_univ_six, Fin.ext_iff, mFourier_pair, fourier_zero]

theorem firstOnLine_horizontal (y : TransverseCell) :
    firstOnLine 0 y =
      (3/20 : ℂ) * ((1 - (fourier 1 (y 0)).re : ℝ) : ℂ) * fourier 1 (y 0) := by
  have hRe : (((fourier 1 (y 0)).re : ℝ) : ℂ) =
      (fourier 1 (y 0) + fourier (-1) (y 0))/2 := by
    rw [Complex.re_eq_add_conj, fourier_neg]
  have hOne : (fourier (-1) (y 0) : ℂ) * fourier 1 (y 0) = 1 := by
    rw [← fourier_add, neg_add_cancel, fourier_zero]
  have hTwo : (fourier 1 (y 0) : ℂ) * fourier 1 (y 0) = fourier 2 (y 0) := by
    rw [← fourier_add]
    norm_num
  calc
    firstOnLine 0 y = (3/20 : ℂ) * fourier 1 (y 0) - 3/40 -
        (3/40 : ℂ) * fourier 2 (y 0) := by
      have h₀ : lineKeeps 0 (firstAxialHarmonicTerms 0).1 := by decide +kernel
      have h₁ : lineKeeps 0 (firstAxialHarmonicTerms 1).1 := by decide +kernel
      have h₂ : lineKeeps 0 (firstAxialHarmonicTerms 2).1 := by decide +kernel
      have h₃ : ¬ lineKeeps 0 (firstAxialHarmonicTerms 3).1 := by decide +kernel
      have h₄ : ¬ lineKeeps 0 (firstAxialHarmonicTerms 4).1 := by decide +kernel
      have h₅ : ¬ lineKeeps 0 (firstAxialHarmonicTerms 5).1 := by decide +kernel
      unfold firstOnLine
      rw [Fin.sum_univ_six, ite_eq_left h₀, ite_eq_left h₁, ite_eq_left h₂,
        ite_eq_right h₃, ite_eq_right h₄, ite_eq_right h₅]
      simp only [firstTerm0, firstTerm1, firstTerm2, mFourier_pair, fourier_zero,
        mul_one, add_zero]
      ring
    _ = _ := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, hRe]
      linear_combination (3/40 : ℂ) * hOne + (3/40 : ℂ) * hTwo

theorem firstOnLine_vertical_norm (y : TransverseCell) : ‖firstOnLine 4 y‖ ≤ 1/8 := by
  rw [firstOnLine_vertical]
  refine (norm_add_le _ _).trans ?_
  norm_num [norm_mul, norm_div, char_norm, Complex.norm_I]

theorem firstOnLine_horizontal_norm (y : TransverseCell) :
    ‖firstOnLine 0 y‖ ≤ (3/20 : ℝ) * (1 - (fourier 1 (y 0)).re) := by
  have h := Complex.abs_re_le_norm (fourier 1 (y 0))
  rw [char_norm] at h
  have hh : 0 ≤ 1 - (fourier 1 (y 0)).re := sub_nonneg.mpr (abs_le.mp h).2
  rw [firstOnLine_horizontal, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hh, char_norm]
  norm_num [norm_div]

theorem firstOnLine_diagonal_norm (y : TransverseCell) : ‖firstOnLine 2 y‖ ≤ 175/1000 := by
  rw [firstOnLine_diagonal]
  refine (norm_sub_le _ _).trans ?_
  norm_num [norm_mul, norm_div, char_norm, Complex.norm_I]

theorem firstOnLine_oblique_norm (y : TransverseCell) : ‖firstOnLine 3 y‖ ≤ 1/8 := by
  rw [firstOnLine_oblique]
  refine (norm_add_le _ _).trans ?_
  norm_num [norm_mul, norm_div, char_norm, Complex.norm_I]

theorem secondOnLine_other (i : Fin 5) (hi : i ≠ 4) (y : TransverseCell) :
    secondOnLine i y = 0 := by
  have hn (i : Fin 5) : lineKeeps i ![0,1] ↔ i = 4 := by
    fin_cases i <;> decide +kernel
  simp [secondOnLine, hn, hi]

theorem secondOnLine_vertical_norm (y : TransverseCell) : ‖secondOnLine 4 y‖ = 49/100 := by
  rw [secondOnLine, ite_eq_left (by decide +kernel)]
  exact secondAxialHarmonic_norm y

/-- The vertical first-order square matrix has diagonal 1/4 and its
literal first-harmonic entry is bounded in norm by 1/8. -/
theorem verticalDegreeOneBlock_ge (y : TransverseCell) (u v : ℂ) :
    (1/8 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      (1/4 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) + 2 * (conj u * firstOnLine 4 y * v).re := by
  have hn : ‖conj u * firstOnLine 4 y * v‖ ≤ (‖u‖ * (1/8)) * ‖v‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (firstOnLine_vertical_norm y) (norm_nonneg u)) (norm_nonneg v)
  have hr := (abs_le.mp (Complex.abs_re_le_norm (conj u * firstOnLine 4 y * v))).1
  nlinarith only [hn, hr, sq_nonneg (‖u‖ - ‖v‖)]

end
end PeriodicAcoustic.Class59
