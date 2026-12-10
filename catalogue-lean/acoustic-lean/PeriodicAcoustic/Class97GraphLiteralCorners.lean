import PeriodicAcoustic.Class97GraphLiteralFullCoefficient

/-! The signed nonsingular vertices of the literal graph field. -/

noncomputable section

open UnitAddTorus
open scoped Matrix ComplexConjugate

namespace PeriodicAcoustic.Class97

/-- The normalized circle profile is exactly the cosine and sine expression
in the literal example. -/
theorem graphLiteralProfile_coe (t : ℝ) :
    graphLiteralProfile (t : UnitAddCircle) =
      3 + Real.cos (2*Real.pi*t)/10 + Real.sin (4*Real.pi*t)/10 := by
  have hChar (n : ℤ) : fourier n (t : UnitAddCircle) =
      (Real.cos (2*Real.pi*(n : ℝ)*t) : ℂ) +
        (Real.sin (2*Real.pi*(n : ℝ)*t) : ℂ) * Complex.I := by
    rw [fourier_coe_apply, Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_I]
    push_cast
    norm_num
    congr 1
    ring
  rw [graphLiteralProfile, Class37.fourier_pow_one 2]
  change 3 + (fourier 1 (t : UnitAddCircle)).re/10 + (fourier (2 : ℤ) (t : UnitAddCircle)).im/10 = _
  rw [hChar 1, hChar 2]
  have hPhase : 2*Real.pi*((2 : ℤ) : ℝ)*t = 4*Real.pi*t := by
    norm_num only [Int.cast_ofNat]
    ring
  simp only [hPhase, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, Int.cast_one]

/-- The matrix combining all entry coefficients of the same Fourier mode. -/
def graphLiteralCoefficientMatrix (r : ℝ) (n : Index) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => mFourierCoeff (fun x : Cell => (graphLiteralField r x i j : ℂ)) n

theorem graphLiteralCoefficientMatrix_positive (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (k l : ℤ) :
    graphLiteralCoefficientMatrix r (Fin.cases 1 (![k,l] : Fin 2 → ℤ)) =
      graphPositiveFullAngularCoeff (r : ℂ) k l := by
  ext i j
  exact graphLiteralFourierCoeff_positive r hr hrSmall k l i j

theorem graphLiteralCoefficientMatrix_negative (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (k l : ℤ) :
    graphLiteralCoefficientMatrix r (Fin.cases (-1) (![k,l] : Fin 2 → ℤ)) =
      (graphPositiveFullAngularCoeff (r : ℂ) (-k) (-l)).map (starRingEnd ℂ) := by
  have hn : -(Fin.cases (1 : ℤ) (![-k,-l] : Fin 2 → ℤ) : Index) =
      (Fin.cases (-1 : ℤ) (![k,l] : Fin 2 → ℤ) : Index) := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · rfl
    · change -(![-k,-l] b) = ![k,l] b
      fin_cases b <;> simp
  rw [← hn]
  ext i j
  change mFourierCoeff (fun x : Cell => (graphLiteralField r x i j : ℂ)) (-_) =
    conj (graphPositiveFullAngularCoeff (r : ℂ) (-k) (-l) i j)
  rw [← mFourierCoeff_conj_of_real, graphLiteralFourierCoeff_positive r hr hrSmall]

theorem graphLiteralCoefficientMatrix_positive_corner (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    {k l : ℤ} (hk : k = -5 ∨ k = 6) (hl : l = -2 ∨ l = 2) :
    (graphLiteralCoefficientMatrix r (Fin.cases 1 (![k,l] : Fin 2 → ℤ))).det ≠ 0 := by
  rw [graphLiteralCoefficientMatrix_positive r hr hrSmall]
  exact graphPositiveFullAngularCoeff_corner (Complex.ofReal_ne_zero.mpr hr) hk hl

theorem graphLiteralCoefficientMatrix_negative_corner (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    {k l : ℤ} (hk : k = -6 ∨ k = 5) (hl : l = -2 ∨ l = 2) :
    (graphLiteralCoefficientMatrix r (Fin.cases (-1) (![k,l] : Fin 2 → ℤ))).det ≠ 0 := by
  rw [graphLiteralCoefficientMatrix_negative r hr hrSmall]
  change ((starRingEnd ℂ).mapMatrix (graphPositiveFullAngularCoeff (r : ℂ) (-k) (-l))).det ≠ 0
  rw [← RingHom.map_det]
  exact star_ne_zero.mpr (graphPositiveFullAngularCoeff_corner
    (Complex.ofReal_ne_zero.mpr hr) (by omega) (by omega))

/-- The positive-axis corner shifts already span all three marked
directions. Every nonzero integer axial covector detects one of them. -/
theorem graphLiteralCorner_detected (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (a b c : ℤ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ k l : ℤ, (k = -5 ∨ k = 6) ∧ (l = -2 ∨ l = 2) ∧
      a+b*k+c*l ≠ 0 ∧
      (graphLiteralCoefficientMatrix r (Fin.cases 1 (![k,l] : Fin 2 → ℤ))).det ≠ 0 := by
  have h : a+b*(-5)+c*(-2) ≠ 0 ∨ a+b*(-5)+c*2 ≠ 0 ∨ a+b*6+c*(-2) ≠ 0 := by
    omega
  rcases h with h|h|h
  · exact ⟨-5, -2, Or.inl rfl, Or.inl rfl, h,
      graphLiteralCoefficientMatrix_positive_corner r hr hrSmall (Or.inl rfl) (Or.inl rfl)⟩
  · exact ⟨-5, 2, Or.inl rfl, Or.inr rfl, h,
      graphLiteralCoefficientMatrix_positive_corner r hr hrSmall (Or.inl rfl) (Or.inr rfl)⟩
  · exact ⟨6, -2, Or.inr rfl, Or.inl rfl, h,
      graphLiteralCoefficientMatrix_positive_corner r hr hrSmall (Or.inr rfl) (Or.inl rfl)⟩

end PeriodicAcoustic.Class97
