import PeriodicAcoustic.Class97RationalCoordinates

/-! Finite Laurent clearing of the actual physical inverse-Jacobian recipe. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class97

open Class31
open private evalTerms evalTerm from PeriodicAcoustic.Class31OpticalFourier

def mappedCoordinateCharacter (Φ : Cell → Cell) (i : Fin 3) (x : Cell) : ℂ :=
  fourier 1 (Φ x i)

private theorem fourier_eq_zpow (n : ℤ) (x : UnitAddCircle) :
    fourier n x = fourier 1 x ^ n := by
  induction x using QuotientAddGroup.induction_on
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private theorem mappedCoordinateCharacter_ne_zero (Φ : Cell → Cell) (i : Fin 3) (x : Cell) :
    mappedCoordinateCharacter Φ i x ≠ 0 := by
  rw [mappedCoordinateCharacter, fourier_apply]
  exact Circle.coe_ne_zero _

theorem rational_comp_fourier {Φ : Cell → Cell}
    (hΦ : ∀ i, RationalFourier (mappedCoordinateCharacter Φ i))
    {f : Cell → ℂ} (hf : FiniteComplexFourier f) : RationalFourier (f ∘ Φ) := by
  obtain ⟨L, hL⟩ := hf
  have hm (n : Index) : RationalFourier (fun x => mFourier n (Φ x)) := by
    change RationalFourier (fun x => ∏ i : Fin 3, fourier (n i) (Φ x i))
    have he : (fun x => ∏ i : Fin 3, fourier (n i) (Φ x i)) =
        fun x => ∏ i : Fin 3, mappedCoordinateCharacter Φ i x ^ n i := by
      funext x
      exact Finset.prod_congr rfl fun i _ => fourier_eq_zpow _ _
    rw [he]
    exact RationalFourier.finset_prod Finset.univ _ fun i _ =>
      (hΦ i).zpow (mappedCoordinateCharacter_ne_zero Φ i) (n i)
  show RationalFourier (fun x => f (Φ x))
  simp_rw [hL]
  clear hL
  induction L with
  | nil => exact RationalFourier.constant 0
  | cons p L ih =>
    change RationalFourier (fun x => p.2 * mFourier p.1 (Φ x) + evalTerms (Φ x) L)
    exact ((RationalFourier.constant p.2).mul (hm p.1)).add ih

private theorem coordinateCharacter_exp (χ : Fin 3 → Cell → ℝ) (i : Fin 3) (x : Cell) :
    mappedCoordinateCharacter (displacementMap χ) i x =
      mFourier (Pi.single i 1) x * Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (χ i x : ℂ) * Complex.I) := by
  rw [mappedCoordinateCharacter, ← mFourier_single]
  have h := displaced_character_identity 0 χ (Pi.single i 1) x
  have h0 : displacementPhase 0 χ x = 1 := by simp [displacementPhase]
  have h1 : displacementPhase (momentum 0 (Pi.single i 1)) χ x =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (χ i x : ℂ) * Complex.I) := by
    unfold displacementPhase
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [momentum]
    · intro j _ hj
      simp [momentum, Pi.single_eq_of_ne hj]
    · simp
  rwa [h0, one_mul, h1] at h

/-- The logarithmic derivative of the actual lifted coordinate phase
is the corresponding entry of the displacement Jacobian. -/
theorem mappedCoordinateCharacter_deriv (χ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ)
    (i j : Fin 3) (x : Cell) :
    coordinateDeriv j (mappedCoordinateCharacter (displacementMap χ) i) x =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (displacementMatrix χ x i j : ℂ) *
        mappedCoordinateCharacter (displacementMap χ) i x := by
  have dχ := (((hχ.complex_coord i).hasDerivAt_translate x j 0).const_mul
    ((2 * Real.pi : ℝ) : ℂ)).mul_const Complex.I
  have hd := ((wave_translation_deriv (Pi.single i 1) j x 0).mul dχ.cexp).deriv
  simp only [coordinateShift_zero, add_zero] at hd
  change deriv (fun t : ℝ => mFourier (Pi.single i 1) (x + coordinateShift j t) *
    Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (χ i (x + coordinateShift j t) : ℂ) * Complex.I)) 0 = _ at hd
  simp_rw [coordinateDeriv, coordinateCharacter_exp]
  rw [hd, hχ.matrix_complex]
  by_cases hij : i = j
  · subst j
    simp only [Pi.single_eq_same, Int.cast_one, mul_one, ite_true]
    ring
  · rw [Pi.single_eq_of_ne (Ne.symm hij)]
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, zero_add, hij, ite_false]
    ring

theorem rational_displacement_jacobian (χ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ)
    (hΦ : ∀ i, RationalFourier (mappedCoordinateCharacter (displacementMap χ) i)) (i j : Fin 3) :
    RationalFourier (fun x => (displacementMatrix χ x i j : ℂ)) := by
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hn := mappedCoordinateCharacter_ne_zero (displacementMap χ) i
  have hp := (hΦ i).coordinateDerivative j
  have hR := hp.div ((RationalFourier.constant c).mul (hΦ i)) (fun x => mul_ne_zero hc (hn x))
  have hEq (x : Cell) :
      coordinateDeriv j (mappedCoordinateCharacter (displacementMap χ) i) x /
          (c * mappedCoordinateCharacter (displacementMap χ) i x) =
        (displacementMatrix χ x i j : ℂ) := by
    rw [mappedCoordinateCharacter_deriv χ hχ]
    change c * _ * _ / _ = _
    field_simp [hc, hn x]
  simpa only [hEq] using hR

private theorem ofReal_matrix_inv (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A⁻¹).map Complex.ofReal = (A.map Complex.ofReal)⁻¹ := by
  ext i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [show (A.map Complex.ofReal).det = (A.det : ℂ) from (Complex.ofRealHom.map_det A).symm]
  have ha := congrFun (congrFun (Complex.ofRealHom.map_adjugate A) i) j
  exact congrArg (fun a : ℂ => (A.det : ℂ)⁻¹ * a) ha

def inverseJacobianTensor (χ : Fin 3 → Cell → ℝ) (B : Field) : Field :=
  fun x i j =>
    let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix χ x
    let C : Matrix (Fin 3) (Fin 3) ℝ := B (displacementMap χ x)
    (D⁻¹ * C * (D⁻¹)ᵀ) i j

/-- One positive squared Laurent denominator clears all nine inverse-Jacobian
entries after composition with the original rational torus map. -/
theorem rational_coordinateClearing (χ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ)
    (hΦ : ∀ i, RationalFourier (mappedCoordinateCharacter (displacementMap χ) i))
    (hn : ∀ x, Matrix.det (displacementMatrix χ x) ≠ 0)
    (B : Field) (hB : ∀ i j, FiniteRealFourier (fun x => B x i j)) :
    ∃ Q : Cell → ℂ, FiniteComplexFourier Q ∧ (∀ x, Q x ≠ 0) ∧
      ∀ p : Cell → ℝ, FiniteRealFourier p → ∀ i j,
        FiniteRealFourier (fun x => p x * (Complex.normSq (Q x) * inverseJacobianTensor χ B x i j)) := by
  let D₀ (x : Cell) : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix χ x
  let C₀ (x : Cell) : Matrix (Fin 3) (Fin 3) ℝ := B (displacementMap χ x)
  let D (x : Cell) := (D₀ x).map Complex.ofReal
  let C (x : Cell) := (C₀ x).map Complex.ofReal
  have hD (i j) : RationalFourier (fun x => D x i j) := rational_displacement_jacobian χ hχ hΦ i j
  have hN (x : Cell) : (D x).det ≠ 0 :=
    fun he => hn x (Complex.ofReal_eq_zero.mp ((Complex.ofRealHom.map_det _).trans he))
  have hI := RationalFourier.matrix_inv D hD hN
  have hC (i j) : RationalFourier (fun x => C x i j) :=
    rational_comp_fourier hΦ (FiniteComplexFourier.ofReal (hB i j))
  have hM (i j) : RationalFourier (fun x => ((D x)⁻¹ * C x * ((D x)⁻¹)ᵀ) i j) :=
    RationalFourier.matrix_mul _ _ (RationalFourier.matrix_mul _ _ hI hC) (fun p q => hI q p) i j
  have hEq (x : Cell) (i j : Fin 3) :
      (inverseJacobianTensor χ B x i j : ℂ) = ((D x)⁻¹ * C x * ((D x)⁻¹)ᵀ) i j := by
    let J := (D₀ x)⁻¹
    change (Complex.ofRealHom.mapMatrix (J * C₀ x * Jᵀ)) i j =
      ((D x)⁻¹ * C x * ((D x)⁻¹)ᵀ) i j
    rw [map_mul, map_mul]
    change ((J.map Complex.ofReal) * C x * (J.map Complex.ofReal)ᵀ) i j = _
    rw [show J.map Complex.ofReal = (D x)⁻¹ from ofReal_matrix_inv (D₀ x)]
  obtain ⟨Q, hQ, hQ0, hP⟩ := RationalFourier.exists_common_squared_denominator
    (fun i : Fin 3 × Fin 3 => fun x => inverseJacobianTensor χ B x i.1 i.2)
    (fun i => by simpa only [hEq] using hM i.1 i.2)
  exact ⟨Q, hQ, hQ0, fun p hp i j => hp.mul (hP (i,j))⟩

end PeriodicAcoustic.Class97
