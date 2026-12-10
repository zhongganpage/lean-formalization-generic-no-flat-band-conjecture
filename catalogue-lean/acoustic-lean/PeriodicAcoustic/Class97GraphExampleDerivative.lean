import PeriodicAcoustic.Class97GraphLift

/-! The exact derivative of the single-frequency graph in the literal example. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class97

open private angularScale angularScale_ne_zero from PeriodicAcoustic.Class97ReflectionDenominators

/-- The (P=1-r\zeta) specialization of the source's graph polynomial. -/
def oneGraphPolynomial (r : ℝ) : Cell → ℂ := smallGraphPolynomial (-(r : ℂ)) 0

private theorem oneGraphPolynomial_eq (r : ℝ) (x : Cell) :
    oneGraphPolynomial r x = 1 - (r : ℂ) * fourier 1 (x 1) := by
  simp [oneGraphPolynomial, smallGraphPolynomial, sub_eq_add_neg]

theorem oneGraphPolynomial_derivative (r : ℝ) (x : Cell) :
    coordinateDeriv 1 (oneGraphPolynomial r) x =
      -angularScale * (r : ℂ) * fourier 1 (x 1) := by
  let n : Index := ![0, 1, 0]
  have hFourier (y : Cell) : mFourier n y = fourier 1 (y 1) := by
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three]
    change fourier 0 (y 0) * fourier 1 (y 1) * fourier 0 (y 2) = _
    simp
  have hh := (wave_translation_deriv n 1 x 0).const_mul (-(r : ℂ))
  have h' := hh.const_add (1 : ℂ)
  have h0 : n 1 = 1 := rfl
  have h := h'.deriv
  simp only [coordinateShift_zero, add_zero, h0, hFourier, Int.cast_one, mul_one] at h
  have he (t : ℝ) : oneGraphPolynomial r (x + coordinateShift 1 t) =
      1 + -(r : ℂ) * fourier 1 ((x + coordinateShift 1 t) 1) := by
    rw [oneGraphPolynomial_eq, sub_eq_add_neg, neg_mul]
  unfold coordinateDeriv
  simp_rw [he]
  rw [h]
  simp only [angularScale, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The graph derivative has the exact denominator and constant leading
term used in the support calculation. -/
theorem oneGraphHeight_derivative (r : ℝ) (hr : |r| < 1) (x : Cell) :
    realCoordinateDeriv 1 (fun y => 2 * argumentHalfGraph (oneGraphPolynomial r) y) x =
      (1-r^2) / ‖oneGraphPolynomial r x‖^2 - 1 := by
  let P := oneGraphPolynomial r
  let Q := ‖P x‖^2
  let g := fun y => 2 * argumentHalfGraph P y
  have hr' : ‖(-(r : ℂ))‖ + ‖(0 : ℂ)‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_zero, add_zero] using hr
  have hP : FiniteComplexFourier P := smallGraphPolynomial_finite _ _
  have hslit (y : Cell) : P y ∈ Complex.slitPlane := smallGraphPolynomial_slitPlane hr' y
  have hnz (y : Cell) : P y ≠ 0 := Complex.slitPlane_ne_zero (hslit y)
  have hs : SmoothPeriodicScalar (fun y => (g y : ℂ)) := argumentHalfGraph_smooth hP hslit
  have hφ := argumentHalfGraph_phase hnz
  have h := clear_graph_coordinate_derivative P g hP.smooth hs hnz hφ 1 x
  let ζ := fourier 1 (x 1)
  have hζ : ζ * conj ζ = 1 := by
    have hn : ‖ζ‖ = 1 := by rw [show ζ = fourier 1 (x 1) from rfl, fourier_apply, Circle.norm_coe]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]
  have hpx : P x = 1 - (r : ℂ) * ζ := oneGraphPolynomial_eq r x
  have hdp : coordinateDeriv 1 P x = -angularScale * (r : ℂ) * ζ :=
    oneGraphPolynomial_derivative r x
  have hc : conj angularScale = -angularScale := by
    simp only [angularScale, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hQ : (Q : ℂ) = (1 - (r : ℂ) * ζ) * (1 - (r : ℂ) * conj ζ) := by
    rw [show Q = ‖P x‖^2 from rfl, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      hpx, map_sub, map_one, map_mul, Complex.conj_ofReal]
  have hCleared :
      angularScale * ((Q * realCoordinateDeriv 1 g x : ℝ) : ℂ) =
        angularScale * (1 - (r : ℂ)^2 - (Q : ℂ)) := by
    calc
      _ = conj (coordinateDeriv 1 P x) * P x - conj (P x) * coordinateDeriv 1 P x := h
      _ = _ := by
        rw [hpx, hdp, hQ]
        simp only [map_mul, map_neg, hc, neg_neg, Complex.conj_ofReal, map_sub, map_one]
        linear_combination -(r : ℂ)^2 * angularScale * hζ
  have hReal : Q * realCoordinateDeriv 1 g x = 1-r^2-Q := by
    exact_mod_cast mul_left_cancel₀ angularScale_ne_zero hCleared
  change realCoordinateDeriv 1 g x = (1-r^2) / Q - 1
  have hQnz : Q ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz x))
  calc
    _ = (1-r^2-Q) / Q := (eq_div_iff hQnz).2 (by linarith)
    _ = _ := by rw [sub_div, div_self hQnz]

end PeriodicAcoustic.Class97
