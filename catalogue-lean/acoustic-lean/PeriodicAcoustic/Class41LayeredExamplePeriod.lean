import PeriodicAcoustic.Class41LayeredExample
import PeriodicAcoustic.Class39OpticalDerivativeBounds

/-! A positive slow fundamental removes the pure transverse periods of
the literal Class 41 example. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class31 Class39 Class43

/-- A single period-one cosine in the horizontal transverse coordinate. -/
def layeredExampleSlowPerturbation (ε : ℝ) (x : Cell) : ℝ :=
  ε * (fourier 1 (x 1)).re

def layeredExampleSlowField (N : ℕ) (ε : ℝ) : Field := fun x i j =>
  if i = j then
    ![layeredExampleAxialProfile N x + layeredExampleSlowPerturbation ε x,
      layeredExampleTransverseProfile x, 1] i
  else 0

private theorem layeredExampleSlowPerturbation_lift (ε : ℝ) (y : Phase) :
    layeredExampleSlowPerturbation ε (torusProjection y) =
      ε * Real.cos (2 * Real.pi * y 1) := by
  simp only [layeredExampleSlowPerturbation, torusProjection, fourier_coe_apply]
  apply congrArg (ε * ·)
  rw [show 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(y 1) / ↑(1 : ℝ) =
      ((2 * Real.pi * y 1 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

theorem layeredExampleSlowPerturbation_smooth (ε : ℝ) :
    SmoothPeriodicScalar (fun x => (layeredExampleSlowPerturbation ε x : ℂ)) := by
  change ContDiff ℝ ∞ (fun x : Phase => (layeredExampleSlowPerturbation ε (torusProjection x) : ℂ))
  simp_rw [layeredExampleSlowPerturbation_lift]
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 1))))

theorem layeredExampleSlowPerturbation_axialBudget (ε : ℝ) (k : ℕ) :
    AxialDerivativesBounded k |ε| (layeredExampleSlowPerturbation ε) := by
  have hder : realCoordinateDeriv 0 (layeredExampleSlowPerturbation ε) = 0 := by
    funext x
    have hc : (fun t : ℝ => layeredExampleSlowPerturbation ε (x + coordinateShift 0 t)) =
        fun _ => layeredExampleSlowPerturbation ε x := by
      funext t
      simp [layeredExampleSlowPerturbation, coordinateShift]
    simp [realCoordinateDeriv, hc]
  have hzero (j : ℕ) : (realCoordinateDeriv 0)^[j] (0 : Cell → ℝ) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      exact deriv_const _ _
  intro j _ x
  cases j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, layeredExampleSlowPerturbation, abs_mul]
    calc
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq
        (by rw [fourier_apply, Circle.norm_coe])) (abs_nonneg _)
      _ = _ := mul_one _
  | succ j =>
    rw [Function.iterate_succ_apply, hder, hzero, Pi.zero_apply, abs_zero]
    exact abs_nonneg _

theorem layeredExampleSlowField_elliptic (N : ℕ) {ε : ℝ} (hε : |ε| ≤ 7/6) :
    RealElliptic (layeredExampleSlowField N ε) 1 := by
  intro x v
  have hα := layeredExampleAxialProfile_floor N x
  have hpert := (abs_le.mp (layeredExampleSlowPerturbation_axialBudget ε 0 0 le_rfl x)).1
  change -|ε| ≤ layeredExampleSlowPerturbation ε x at hpert
  have h0 : 1 ≤ layeredExampleAxialProfile N x + layeredExampleSlowPerturbation ε x := by
    linarith
  have hA := mul_le_mul_of_nonneg_right h0 (sq_nonneg (v 0))
  have hB := mul_le_mul_of_nonneg_right (layeredExampleTransverseProfile_floor x) (sq_nonneg (v 1))
  simp [layeredExampleSlowField, Fin.sum_univ_three, ← pow_two]
  linarith

theorem layeredExampleSlowField_finiteRealFourier (N : ℕ) (ε : ℝ) (i j : Fin 3) :
    FiniteRealFourier (fun x => layeredExampleSlowField N ε x i j) := by
  have hpert : FiniteRealFourier (layeredExampleSlowPerturbation ε) := by
    have h : (fun x : Cell => ε * (mFourier (Pi.single 1 1) x).re) =
        layeredExampleSlowPerturbation ε := by
      funext x
      rw [mFourier_single]
      rfl
    rw [← h]
    exact (FiniteRealFourier.const ε).mul (FiniteRealFourier.cosMode (Pi.single 1 1))
  by_cases h : i = j
  · subst j
    fin_cases i
    · exact (layeredExampleField_finiteRealFourier N 0 0).add hpert
    · exact layeredExampleField_finiteRealFourier N 1 1
    · exact layeredExampleField_finiteRealFourier N 2 2
  · simp only [layeredExampleSlowField, ite_eq_right h]
    exact FiniteRealFourier.const 0

private theorem circle_zero_of_cos_eq_one (r : ℝ) (hr : Real.cos (2 * Real.pi * r) = 1) :
    (r : UnitAddCircle) = 0 := by
  obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).mp hr
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨j, ?_⟩
  rw [zsmul_eq_mul, mul_one]
  apply (mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  nlinarith only [hj]

/-- The perturbed tensor has no proper pure transverse period. The two
diagonal entries attain their transverse maxima at the origin, and equality
there forces each fundamental cosine to equal one. -/
theorem layeredExampleSlowField_no_short_transverse_period (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) (v : Cell) (hv₀ : v 0 = 0)
    (hv : ∀ x, layeredExampleSlowField N ε (x + v) = layeredExampleSlowField N ε x) :
    v = 0 := by
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective v
  have hz := congrFun (congrFun (hv 0) 1) 1
  have h0 : torusProjection (0 : Phase) = 0 := by
    funext i
    simp [torusProjection]
  simp only [zero_add, layeredExampleSlowField, ite_true,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hz
  rw [← h0, layeredExampleTransverseProfile_lift, layeredExampleTransverseProfile_lift] at hz
  have hz' : torusProjection y 2 = 0 := by
    apply circle_zero_of_cos_eq_one
    simp only [Pi.zero_apply, mul_zero, Real.cos_zero] at hz
    linarith
  let y' : Phase := ![0, y 1, 0]
  have hy' : torusProjection y' = torusProjection y := by
    funext i
    fin_cases i
    · simpa [y', torusProjection] using hv₀.symm
    · rfl
    · simpa [y', torusProjection] using hz'.symm
  have hx := congrFun (congrFun (hv 0) 0) 0
  simp only [zero_add, layeredExampleSlowField, ite_true, Matrix.cons_val_zero] at hx
  rw [← hy', ← h0, layeredExampleAxialProfile_lift, layeredExampleAxialProfile_lift,
    layeredExampleSlowPerturbation_lift, layeredExampleSlowPerturbation_lift] at hx
  have hy'₂ : y' 2 = 0 := rfl
  simp only [y', Matrix.cons_val_zero, Matrix.cons_val_one, hy'₂, Pi.zero_apply, mul_zero,
    Real.cos_zero, Real.sin_zero, zero_mul, zero_add, add_zero] at hx
  have hcos : Real.cos (2 * Real.pi * y 1) = 1 := by
    apply le_antisymm (Real.cos_le_one _)
    by_contra! h
    linarith only [hx, Real.cos_le_one (2 * Real.pi * ((N : ℝ) * y 1)),
      mul_lt_mul_of_pos_left h hε]
  have hx' : torusProjection y 1 = 0 := circle_zero_of_cos_eq_one _ hcos
  funext i
  fin_cases i
  · exact hv₀
  · exact hx'
  · exact hz'

end PeriodicAcoustic.Class41
