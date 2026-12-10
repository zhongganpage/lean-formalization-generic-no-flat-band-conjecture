import PeriodicAcoustic.Class97GraphFourier
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! An actual periodic graph lift for the source's small Laurent seed. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class97

/-- Half of the graph height, using a periodic argument on the slit plane. -/
def argumentHalfGraph (P : Cell → ℂ) (x : Cell) : ℝ :=
  -(P x).arg / (2 * Real.pi)

theorem argumentHalfGraph_transverse {P : Cell → ℂ} (ht : TransverseFunction P) :
    TransverseFunction (argumentHalfGraph P) :=
  fun x y h => congrArg (fun z : ℂ => -z.arg / (2 * Real.pi)) (ht x y h)

theorem argumentHalfGraph_smooth {P : Cell → ℂ} (hP : FiniteComplexFourier P)
    (hslit : ∀ x, P x ∈ Complex.slitPlane) :
    SmoothPeriodicScalar (fun x => ((2 * argumentHalfGraph P x : ℝ) : ℂ)) := by
  have hLog : ContDiff ℝ ∞ (fun y : Phase => Complex.log (P (torusProjection y))) := by
    apply contDiff_iff_contDiffAt.2
    intro y
    have hAt := (Complex.contDiffAt_log (n := ∞) (hslit (torusProjection y))).restrict_scalars ℝ
    exact hAt.comp y hP.smooth.contDiffAt
  have hArg : ContDiff ℝ ∞ (fun y : Phase => (P (torusProjection y)).arg) := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
      Complex.imCLM.contDiff.comp hLog
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (hArg.neg.div_const (2 * Real.pi)))

theorem argumentHalfGraph_phase {P : Cell → ℂ} (hnz : ∀ x, P x ≠ 0) (x : Cell) :
    fourier 1 ((2 * argumentHalfGraph P x : ℝ) : UnitAddCircle) = conj (P x) / P x := by
  let z := P x
  let θ : ℂ := (z.arg : ℂ) * Complex.I
  have harg : (‖z‖ : ℂ) * Complex.exp θ = z := Complex.norm_mul_exp_arg_mul_I z
  have hχ : (‖z‖ : ℂ) * Complex.exp (-θ) = conj z := by
    have h := congrArg (starRingEnd ℂ) harg
    simpa only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, mul_neg, θ] using h
  have hexp : fourier 1 ((2 * argumentHalfGraph P x : ℝ) : UnitAddCircle) =
      Complex.exp (-θ) * Complex.exp (-θ) := by
    rw [fourier_coe_apply, ← Complex.exp_add]
    simp only [argumentHalfGraph, Int.cast_one, Complex.ofReal_one, mul_one, div_one,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, θ]
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπ]
    ring
  rw [hexp]
  change Complex.exp (-θ) * Complex.exp (-θ) = conj z / z
  have hznz : z ≠ 0 := hnz x
  apply (eq_div_iff hznz).2
  calc
    _ = (‖z‖ : ℂ) * Complex.exp (-θ) * (Complex.exp (-θ) * Complex.exp θ) := by
      conv_lhs => rw [← harg]
      ring
    _ = conj z := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, hχ]

/-- The source's explicit two-frequency transverse Laurent polynomial. -/
def smallGraphPolynomial (r s : ℂ) (x : Cell) : ℂ :=
  1 + r * fourier 1 (x 1) + s * fourier 1 (x 2)

theorem smallGraphPolynomial_transverse (r s : ℂ) :
    TransverseFunction (smallGraphPolynomial r s) := by
  intro x y h
  rw [smallGraphPolynomial, smallGraphPolynomial, h 1 (by decide), h 2 (by decide)]

theorem smallGraphPolynomial_finite (r s : ℂ) : FiniteComplexFourier (smallGraphPolynomial r s) := by
  have h1 (x : Cell) : mFourier (![0, 1, 0] : Index) x = fourier 1 (x 1) := by
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three]
    change fourier 0 (x 0) * fourier 1 (x 1) * fourier 0 (x 2) = _
    simp
  have h2 (x : Cell) : mFourier (![0, 0, 1] : Index) x = fourier 1 (x 2) := by
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three]
    change fourier 0 (x 0) * fourier 0 (x 1) * fourier 1 (x 2) = _
    simp
  have h := ((FiniteComplexFourier.constant 1).add
    ((FiniteComplexFourier.constant r).mul (FiniteComplexFourier.character ![0, 1, 0]))).add
      ((FiniteComplexFourier.constant s).mul (FiniteComplexFourier.character ![0, 0, 1]))
  change FiniteComplexFourier (fun x => 1 + r * fourier 1 (x 1) + s * fourier 1 (x 2))
  simpa only [h1, h2] using h

theorem smallGraphPolynomial_re_pos {r s : ℂ} (hrs : ‖r‖ + ‖s‖ < 1) (x : Cell) :
    0 < (smallGraphPolynomial r s x).re := by
  have hnorm (j : Fin 3) : ‖fourier 1 (x j)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have h1 : -‖r‖ ≤ (r * fourier 1 (x 1)).re := by
    have h := Complex.re_le_norm (-(r * fourier 1 (x 1)))
    rw [Complex.neg_re, norm_neg, norm_mul, hnorm, mul_one] at h
    linarith
  have h2 : -‖s‖ ≤ (s * fourier 1 (x 2)).re := by
    have h := Complex.re_le_norm (-(s * fourier 1 (x 2)))
    rw [Complex.neg_re, norm_neg, norm_mul, hnorm, mul_one] at h
    linarith
  simp only [smallGraphPolynomial, Complex.add_re, Complex.one_re]
  linarith

theorem smallGraphPolynomial_slitPlane {r s : ℂ} (hrs : ‖r‖ + ‖s‖ < 1) (x : Cell) :
    smallGraphPolynomial r s x ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (smallGraphPolynomial_re_pos hrs x))

/-- Source example with a literal smooth lift and the finite Fourier
spectral theorem for every positive trigonometric seed. -/
theorem smallGraphPolynomial_elliptic_noFlat
    (friedlander : Class03.FriedlanderReflectionTheorem)
    (r s : ℂ) (hrs : ‖r‖ + ‖s‖ < 1) (A : TrigTensor)
    {M : ℕ} (hM : 2 ≤ M) (hfreq : ∀ n ∈ A.frequencies, (n 0).natAbs + 2 ≤ M)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a) :
    let P := smallGraphPolynomial r s
    let ψ := argumentHalfGraph P
    let B := graphSymmetrize ψ (fun x => (‖P x‖^2)^M) A.field
    (∀ i j, Class31.FiniteRealFourier (fun x => B x i j)) ∧
    (∃ b > 0, RealElliptic B b) ∧ NoFlatOn B univ := by
  let P := smallGraphPolynomial r s
  have hP := smallGraphPolynomial_finite r s
  have ht := smallGraphPolynomial_transverse r s
  have hslit := smallGraphPolynomial_slitPlane hrs
  have hnz (x : Cell) : P x ≠ 0 := Complex.slitPlane_ne_zero (hslit x)
  exact graphFourier_elliptic_noFlat_from_reflection friedlander (argumentHalfGraph P)
    (argumentHalfGraph_transverse ht) (argumentHalfGraph_smooth hP hslit) P ht hP hnz
    (argumentHalfGraph_phase hnz) A hM hfreq ha hell

end PeriodicAcoustic.Class97
