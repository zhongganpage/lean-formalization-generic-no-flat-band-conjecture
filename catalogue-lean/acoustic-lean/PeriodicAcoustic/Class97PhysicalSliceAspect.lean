import PeriodicAcoustic.Class97GraphAspectBounds

/-! The two separated aspect ranges are realized by the literal graph tensor. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Matrix ComplexConjugate

namespace PeriodicAcoustic.Class97

open private oneGraphPolynomial_eq from PeriodicAcoustic.Class97GraphExampleDerivative

def transverseSchurAspectSq (A : Field) (x : Cell) : ℝ :=
  A x 2 2 / (A x 1 1 - (A x 0 1)^2 / A x 0 0)

def literalGraphTensor (r : ℝ) (h : Cell → ℝ) : Field :=
  graphSymmetrize (argumentHalfGraph (oneGraphPolynomial r))
    (fun x => ‖oneGraphPolynomial r x‖^6) (diagonalGraphSeed h)

private theorem oneGraph_ignores_third (r : ℝ) (x y : Cell) (h : x 1 = y 1) :
    oneGraphPolynomial r x = oneGraphPolynomial r y := by
  simp only [oneGraphPolynomial_eq, h]

private theorem literalGraphTensor_matrices (r : ℝ) (h : Cell → ℝ) (hh : TransverseFunction h)
    (x : Cell) :
    fieldMatrix (literalGraphTensor r h) x =
      (‖oneGraphPolynomial r x‖ ^ 6 * h x) •
        graphSliceMatrix (3 + (fourier 1 (x 0)).re)
          (3 + (fourier 1 (graphMirror (argumentHalfGraph (oneGraphPolynomial r)) x 0)).re)
          (realCoordinateDeriv 1 (fun y => 2 * argumentHalfGraph (oneGraphPolynomial r) y) x) := by
  have hP : TransverseFunction (oneGraphPolynomial r) :=
    fun x y hxy => oneGraph_ignores_third r x y (hxy 1 (by decide))
  have hψ := argumentHalfGraph_transverse hP
  have hQ : TransverseFunction (fun y => ‖oneGraphPolynomial r y‖^6) :=
    fun x y hxy => congrArg (fun z : ℂ => ‖z‖^6) (hP x y hxy)
  apply diagonalGraphSeed_tensor _ _ h hψ hQ hh x
  unfold realCoordinateDeriv
  have he : (fun t : ℝ => 2 * argumentHalfGraph (oneGraphPolynomial r) (x + coordinateShift 2 t)) =
      fun _ => 2 * argumentHalfGraph (oneGraphPolynomial r) x := by
    funext t
    unfold argumentHalfGraph
    rw [oneGraph_ignores_third r _ x]
    simp [coordinateShift]
  rw [he, deriv_const]

/-- The literal slice at zero and the one at a half period have disjoint
normalized Schur aspect ranges for a uniform explicit range of parameters. -/
theorem literalGraphTensor_aspect_at_sign (r : ℝ) (hr : |r| ≤ 1/20)
    (h : Cell → ℝ) (hh : TransverseFunction h) (hpos : ∀ x, 0 < h x)
    (x : Cell) (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (hphase : fourier 1 (x 0) = (sign : ℂ)) :
    let P := oneGraphPolynomial r x
    let c := (conj P/P).re
    let d := realCoordinateDeriv 1 (fun y => 2 * argumentHalfGraph (oneGraphPolynomial r) y) x
    transverseSchurAspectSq (literalGraphTensor r h) x =
      graphSliceAspectSq (3+sign) (3+sign*c) d := by
  let P := oneGraphPolynomial r
  let ψ := argumentHalfGraph P
  let c := (conj (P x) / P x).re
  let d := realCoordinateDeriv 1 (fun y => 2 * ψ y) x
  let s := ‖P x‖^6 * h x
  have hr' : |r| < 1 := hr.trans_lt (by norm_num)
  have hNZ (y : Cell) : P y ≠ 0 := Complex.slitPlane_ne_zero
    (smallGraphPolynomial_slitPlane (by simpa [Complex.norm_real] using hr') y)
  have hs : s ≠ 0 := (mul_pos (pow_pos (norm_pos_iff.mpr (hNZ x)) _) (hpos x)).ne'
  have hψ : TransverseFunction ψ :=
    argumentHalfGraph_transverse (fun x y hxy => oneGraph_ignores_third r x y (hxy 1 (by decide)))
  have hmirror : (fourier 1 (graphMirror ψ x 0)).re = sign*c := by
    have he (z w : UnitAddCircle) : fourier 1 (z+w) = fourier 1 z * fourier 1 w := by
      rw [fourier_one, fourier_one, fourier_one, AddCircle.toCircle_add, Circle.coe_mul]
    have hNeg (z : UnitAddCircle) : fourier 1 (-z) = conj (fourier 1 z) := by
      simp only [fourier_one, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    rw [graphMirror_axial hψ, he, hNeg, argumentHalfGraph_phase hNZ, hphase, Complex.conj_ofReal]
    simp [Complex.mul_re, c]
  have hm := literalGraphTensor_matrices r h hh x
  change fieldMatrix (literalGraphTensor r h) x = s •
    graphSliceMatrix (3 + (fourier 1 (x 0)).re)
      (3 + (fourier 1 (graphMirror ψ x 0)).re) d at hm
  rw [hphase, Complex.ofReal_re, hmirror] at hm
  have ha : 0 < 3+sign := by rcases hsign with rfl|rfl <;> norm_num
  have hc := oneGraph_phase_real_bounds r hr x
  have hb : 0 < 3+sign*c := by
    change 3/4 ≤ c ∧ c ≤ 1 at hc
    rcases hsign with rfl|rfl <;> simp <;> linarith [hc.1,hc.2]
  have hax : 0 < graphSliceAxial (3+sign) (3+sign*c) d :=
    add_pos_of_pos_of_nonneg (add_pos ha hb) (mul_nonneg hb.le (sq_nonneg d))
  change (fieldMatrix (literalGraphTensor r h) x) 2 2 /
      ((fieldMatrix (literalGraphTensor r h) x) 1 1 -
        ((fieldMatrix (literalGraphTensor r h) x) 0 1)^2 /
          (fieldMatrix (literalGraphTensor r h) x) 0 0) = _
  rw [hm]
  change s * ((3+sign)+(3+sign*c)+2) /
    (s * ((3+sign)+(3+sign*c)) - (s * ((3+sign*c)*d))^2 /
      (s * graphSliceAxial (3+sign) (3+sign*c) d)) = graphSliceAspectSq (3+sign) (3+sign*c) d
  unfold graphSliceAspectSq graphSliceSchur
  field_simp [hs, hax.ne']

/-- Two actual axial slices of the source tensor have separated Schur
aspect ranges uniformly in the transverse variables. -/
theorem literalGraphTensor_separated_slices (r : ℝ) (hr : |r| ≤ 1/20)
    (h : Cell → ℝ) (hh : TransverseFunction h) (hpos : ∀ x, 0 < h x)
    (x y : Cell) (hx : x 0 = 0) (hy : y 0 = ((1/2 : ℝ) : UnitAddCircle)) :
    transverseSchurAspectSq (literalGraphTensor r h) x < 7/5 ∧
      7/5 < transverseSchurAspectSq (literalGraphTensor r h) y := by
  have hxp : fourier 1 (x 0) = ((1 : ℝ) : ℂ) := by rw [hx, fourier_eval_zero, Complex.ofReal_one]
  have hyp : fourier 1 (y 0) = ((-1 : ℝ) : ℂ) := by
    rw [hy, fourier_coe_apply, Complex.ofReal_neg, Complex.ofReal_one]
    convert Complex.exp_pi_mul_I using 1
    push_cast
    ring_nf
  rw [literalGraphTensor_aspect_at_sign r hr h hh hpos x 1 (Or.inl rfl) hxp]
  rw [literalGraphTensor_aspect_at_sign r hr h hh hpos y (-1) (Or.inr rfl) hyp]
  constructor
  · simpa only [show (3 + 1 : ℝ) = 4 by norm_num, one_mul] using (oneGraph_aspectSq_separated r hr x).1
  · simpa only [show (3 + -1 : ℝ) = 2 by norm_num, neg_one_mul, ← sub_eq_add_neg] using
      (oneGraph_aspectSq_separated r hr y).2

end PeriodicAcoustic.Class97
