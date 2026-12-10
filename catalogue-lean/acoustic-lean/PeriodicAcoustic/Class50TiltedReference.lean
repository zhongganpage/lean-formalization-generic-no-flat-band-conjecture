import PeriodicAcoustic.Class49LowWindow

/-! The conserved tilted Fourier label and the exact reference form of
Class 50 at the real side phase. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class50

open Class49

attribute [local instance] circleHaarMeasureSpace

/-- The reference strong harmonic shifts the axial label by two and
the second transverse label by one. -/
def tiltedShift : Index := g 2 0 1

/-- The first transverse label is independent of the reference form.
This is the other conserved label in the two active coordinates. -/
def tiltedLabel (n : Index) : ℤ := 2 * n 2 - n 0 + 1

theorem tiltedLabel_sub_shift (n : Index) : tiltedLabel (n - tiltedShift) = tiltedLabel n := by
  change 2 * (n 2 - 1) - (n 0 - 2) + 1 = 2 * n 2 - n 0 + 1
  ring

theorem firstTransverse_sub_tiltedShift (n : Index) : (n - tiltedShift) 1 = n 1 := by
  change n 1 - 0 = n 1
  exact sub_zero _

theorem axialParity_sub_tiltedShift (n : Index) : (n - tiltedShift) 0 % 2 = n 0 % 2 := by
  change (n 0 - 2) % 2 = n 0 % 2
  omega

theorem transverseMomentum_eq_tiltedLabel (n : Index) :
    2 * (n 2 : ℝ) + 1 = (n 0 : ℝ) + (tiltedLabel n : ℝ) := by
  simp only [tiltedLabel, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  ring

/-- The shifted diagonal in units of π² after the substitution
`v_n = n u_n`. -/
def tiltedDiagonal (L : ℝ) (w n : ℤ) : ℝ :=
  4 + (((n : ℝ) + (w : ℝ)) ^ 2 - L) / (n : ℝ) ^ 2

/-- Axially weighted Fourier coefficients of a physical trial vector. -/
def tiltedAmplitude (u : FormVector sidePhase) (n : Index) : ℂ :=
  ((n 0 : ℝ) : ℂ) * mFourierCoeff u.val n

/-- The axial strong harmonic and the second transverse kinetic form.
The independent first transverse kinetic form is added separately. -/
def tiltedReferenceForm (u : FormVector sidePhase) : ℝ :=
  (∫ x : Cell, alpha2 x * ‖u.grad 0 x‖ ^ 2) + ‖u.grad 2‖ ^ 2

private theorem alpha2_pairing (f : CellL2) :
    (∫ x : Cell, alpha2 x * ‖f x‖ ^ 2) =
      ‖f‖ ^ 2 + (49 / 50) * (inner ℂ f (characterL2Mul tiltedShift f)).re := by
  rw [Transverse.char_inner]
  have hi := (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  have hn := (mass_fourierCoeff f).symm.trans (mass_eq_norm f)
  calc
    _ = ∫ x : Cell, ‖f x‖ ^ 2 + (49 / 50) * (cosine tiltedShift x * ‖f x‖ ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by unfold alpha2 tiltedShift; ring)
    _ = _ := by
      rw [integral_add hi ((Transverse.cos_integrable tiltedShift f).const_mul _),
        integral_const_mul, hn]

private theorem axial_gradient_tiltedAmplitude (u : FormVector sidePhase) (n : Index) :
    mFourierCoeff (u.grad 0) n = ((2 * Real.pi : ℝ) : ℂ) * tiltedAmplitude u n := by
  rw [u.grad_coeff]
  simp only [momentum, sidePhase, Matrix.cons_val_zero, add_zero, tiltedAmplitude, Complex.ofReal_mul]
  ring

private theorem second_gradient_tiltedLabel (u : FormVector sidePhase) (n : Index) :
    mFourierCoeff (u.grad 2) n =
      ((Real.pi * ((n 0 : ℝ) + (tiltedLabel n : ℝ)) : ℝ) : ℂ) * mFourierCoeff u.val n := by
  rw [u.grad_coeff, ← transverseMomentum_eq_tiltedLabel]
  have hk : sidePhase 2 = Real.pi := rfl
  simp only [momentum, hk]
  push_cast
  ring

private theorem shifted_diagonal_term (u : FormVector sidePhase) (hm : ZeroAxialMean u.val)
    (L : ℝ) (n : Index) :
    ‖mFourierCoeff (u.grad 0) n‖ ^ 2 + ‖mFourierCoeff (u.grad 2) n‖ ^ 2 -
      (L * Real.pi ^ 2) * ‖mFourierCoeff u.val n‖ ^ 2 =
        Real.pi ^ 2 * (tiltedDiagonal L (tiltedLabel n) (n 0) * ‖tiltedAmplitude u n‖ ^ 2) := by
  rw [axial_gradient_tiltedAmplitude, second_gradient_tiltedLabel]
  by_cases hn : n 0 = 0
  · simp [tiltedAmplitude, hm n hn]
  have hnR : (n 0 : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [tiltedAmplitude, tiltedDiagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hnR]
  ring

private theorem tilted_edge_term (u : FormVector sidePhase) (n : Index) :
    (49 / 50 : ℝ) * (conj (mFourierCoeff (u.grad 0) n) *
        mFourierCoeff (u.grad 0) (n - tiltedShift)).re =
      Real.pi ^ 2 * (2 * (49 / 25) *
        (conj (tiltedAmplitude u n) * tiltedAmplitude u (n - tiltedShift)).re) := by
  rw [axial_gradient_tiltedAmplitude, axial_gradient_tiltedAmplitude]
  simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The genuine shifted weak reference form is exactly the sum of the
conserved-label Jacobi rows. This holds on the whole form graph and the
Fourier series in the statement is summable. -/
theorem tiltedReference_shift_hasSum (u : FormVector sidePhase) (hm : ZeroAxialMean u.val)
    (L : ℝ) :
    HasSum (fun n : Index => Real.pi ^ 2 *
      (tiltedDiagonal L (tiltedLabel n) (n 0) * ‖tiltedAmplitude u n‖ ^ 2 +
      2 * (49 / 25) * (conj (tiltedAmplitude u n) * tiltedAmplitude u (n - tiltedShift)).re))
      (tiltedReferenceForm u - L * Real.pi ^ 2 * ‖u.val‖ ^ 2) := by
  rw [tiltedReferenceForm, alpha2_pairing]
  have hs := (((Transverse.sq_sum (u.grad 0)).add
    ((Transverse.cross_sum (u.grad 0) tiltedShift).mul_left (49 / 50 : ℝ))).add
      (Transverse.sq_sum (u.grad 2))).sub ((Transverse.sq_sum u.val).mul_left (L * Real.pi ^ 2))
  apply hs.congr_fun
  intro n
  symm
  change ‖mFourierCoeff (u.grad 0) n‖ ^ 2 +
    (49 / 50 : ℝ) * (conj (mFourierCoeff (u.grad 0) n) *
      mFourierCoeff (u.grad 0) (n - tiltedShift)).re + ‖mFourierCoeff (u.grad 2) n‖ ^ 2 -
    (L * Real.pi ^ 2) * ‖mFourierCoeff u.val n‖ ^ 2 = _
  rw [tilted_edge_term]
  linear_combination shifted_diagonal_term u hm L n

end PeriodicAcoustic.Class50
