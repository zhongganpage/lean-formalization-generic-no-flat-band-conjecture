import PeriodicAcoustic.Class97GraphHullEvaluation
import PeriodicAcoustic.Class97GraphLiteralAxial

/-! The positive axial slice of the literal graph field is exactly the
finite two-dimensional Laurent table. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped Matrix BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class97

open Class37 Class43
open private graphVertexEntry from PeriodicAcoustic.Class97GraphHullPolynomial
open private oneGraphPolynomial_eq from PeriodicAcoustic.Class97GraphExampleDerivative

set_option maxHeartbeats 750000 in
/-- The physical graph chart represented by its two transverse circle
characters. This exact correspondence applies to every axial mode. -/
theorem graphLiteralSlice_complexChart (r : ℝ) (hrSmall : |r| < 1) (y : TransverseCell) :
    let x₀ := axialCirclePoint 0 y
    let P := oneGraphPolynomial r
    let ψ := argumentHalfGraph P
    let z := fourier 1 (y 0)
    let w := fourier 1 (y 1)
    let p := 1-(r : ℂ)*z
    let c := 1-(r : ℂ)*z⁻¹
    let Q := ‖P x₀‖^2
    let f := graphLiteralProfile (y 0) * graphLiteralProfile (y 1)
    let J := graphJacobian ψ x₀
    let H := fourier 1 ((2 * ψ x₀ : ℝ) : UnitAddCircle)
    let Jc := graphVertexJacobian + ((1-(r : ℂ)^2)/(p*c)) • graphVertexEntry
    z ≠ 0 ∧ w ≠ 0 ∧ p ≠ 0 ∧ c ≠ 0 ∧ (Q : ℂ) = p*c ∧ H⁻¹ = p/c ∧
      J.map Complex.ofRealHom = Jc ∧ (f : ℂ) = graphAngularValue z * graphAngularValue w := by
  intro x₀ P ψ z w p c Q f J H Jc
  have hrNorm : ‖(-(r : ℂ))‖ + ‖(0 : ℂ)‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_zero, add_zero] using hrSmall
  have hnz (x : Cell) : P x ≠ 0 :=
    Complex.slitPlane_ne_zero (smallGraphPolynomial_slitPlane hrNorm x)
  have hZnorm (t : UnitAddCircle) : ‖fourier 1 t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hZunit (t : UnitAddCircle) : fourier 1 t * conj (fourier 1 t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hZnorm, one_pow, Complex.ofReal_one]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from hZnorm (y 0)]; norm_num)
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖w‖ = 1 from hZnorm (y 1)]; norm_num)
  have hzConj : conj z = z⁻¹ :=
    mul_left_cancel₀ hz ((hZunit (y 0)).trans (mul_inv_cancel₀ hz).symm)
  have hpx : P x₀ = p := oneGraphPolynomial_eq r x₀
  have hcbar : conj (P x₀) = c := by
    rw [hpx]
    simp only [p, map_sub, map_mul, map_one, Complex.conj_ofReal, hzConj, c]
  have hp : p ≠ 0 := hpx ▸ hnz x₀
  have hc : c ≠ 0 := hcbar ▸ (star_ne_zero.mpr (hnz x₀))
  have hQ : (Q : ℂ) = p*c := by
    rw [show Q = ‖P x₀‖^2 from rfl, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      hcbar, hpx]
  have hH : H⁻¹ = p/c := by
    change (fourier 1 ((2*ψ x₀ : ℝ) : UnitAddCircle))⁻¹ = _
    rw [argumentHalfGraph_phase hnz x₀, inv_div, hcbar, hpx]
  have hD₁ : realCoordinateDeriv 1 (fun y => 2 * ψ y) x₀ = (1-r^2)/Q - 1 :=
    oneGraphHeight_derivative r hrSmall x₀
  have hD₂ : realCoordinateDeriv 2 (fun y => 2 * ψ y) x₀ = 0 := by
    have he : (fun t : ℝ => 2 * ψ (x₀ + coordinateShift 2 t)) = fun _ => 2 * ψ x₀ := by
      funext t
      have hEq : P (x₀ + coordinateShift 2 t) = P x₀ := by
        simp [P, oneGraphPolynomial_eq, coordinateShift]
      simp only [ψ, argumentHalfGraph, hEq]
    rw [realCoordinateDeriv, he, deriv_const]
  have hD₁C : (realCoordinateDeriv 1 (fun y => 2 * ψ y) x₀ : ℂ) =
      (1-(r : ℂ)^2)/(p*c)-1 := by
    rw [hD₁, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_one, hQ]
  have hJ : J.map Complex.ofRealHom = Jc := by
    ext k l
    fin_cases k <;> fin_cases l
    all_goals simp [J, Jc, graphJacobian, graphVertexJacobian, graphVertexEntry, hD₁C, hD₂,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    all_goals ring
  have hf : (f : ℂ) = graphAngularValue z * graphAngularValue w := by
    rw [graphAngularValue_eq_real (hZunit (y 0)), graphAngularValue_eq_real (hZunit (y 1))]
    exact Complex.ofReal_mul _ _
  exact ⟨hz, hw, hp, hc, hQ, hH, hJ, hf⟩

set_option maxHeartbeats 750000 in
/-- The table assembled from the endpoint polynomials evaluates to the
first axial Fourier coefficient of the actual graph tensor. -/
theorem graphLiteralAxialSlice_fourier_series (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (y : TransverseCell) (i j : Fin 3) :
    axialSliceFourierCoeff (fun x => graphLiteralField r x i j) y 1 =
      ∑ k ∈ Finset.Icc (-5 : ℤ) 6, ∑ l ∈ Finset.Icc (-2 : ℤ) 2,
        graphPositiveFullAngularCoeff (r : ℂ) k l i j * (fourier 1 (y 0))^k * (fourier 1 (y 1))^l := by
  let x₀ := axialCirclePoint 0 y
  let P := oneGraphPolynomial r
  let ψ := argumentHalfGraph P
  let z := fourier 1 (y 0)
  let w := fourier 1 (y 1)
  let p := 1-(r : ℂ)*z
  let c := 1-(r : ℂ)*z⁻¹
  let Q := ‖P x₀‖^2
  let f := graphLiteralProfile (y 0) * graphLiteralProfile (y 1)
  let J := graphJacobian ψ x₀
  let H := fourier 1 ((2 * ψ x₀ : ℝ) : UnitAddCircle)
  let Jc := graphVertexJacobian + ((1-(r : ℂ)^2)/(p*c)) • graphVertexEntry
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  obtain ⟨hz, hw, hp, hc, hq, hh, hj, hₐ⟩ := graphLiteralSlice_complexChart r hrSmall y
  have hQ : (Q : ℂ) = p*c := hq
  have hH : H⁻¹ = p/c := hh
  have hJ : J.map Complex.ofRealHom = Jc := hj
  have hf : (f : ℂ) = graphAngularValue z * graphAngularValue w := hₐ
  have hJJ : ((J * Jᵀ) i j : ℂ) = (Jc * Jcᵀ) i j := by
    calc
      _ = ((J * Jᵀ).map Complex.ofRealHom) i j := rfl
      _ = (J.map Complex.ofRealHom * (J.map Complex.ofRealHom)ᵀ) i j := by
        rw [Matrix.map_mul]
        rfl
      _ = _ := by rw [hJ]
  have hI : ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℂ) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hscale : ((Q^3*f/2 : ℝ) : ℂ) = (p*c)^3 * (graphAngularValue z * graphAngularValue w) / 2 := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, hQ, hf]
  change _ = ∑ k ∈ Finset.Icc (-5 : ℤ) 6, ∑ l ∈ Finset.Icc (-2 : ℤ) 2,
    graphPositiveFullAngularCoeff (r : ℂ) k l i j * z^k * w^l
  rw [graphLiteralAxialSlice_positive, graphPositiveFullAngularCoeff_eval hrC hz hw hp hc i j]
  change ((Q^3*f/2 : ℝ) : ℂ) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℂ) +
    ((Q^3*f/2 : ℝ) : ℂ) * H⁻¹ * ((J*Jᵀ) i j : ℂ) =
      (graphAngularValue z * graphAngularValue w / 2) *
        ((p*c)^3 * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j + ((p*c)^3 * (p/c)) * (Jc*Jcᵀ) i j)
  rw [hscale, hI, hH, hJJ]
  ring

end PeriodicAcoustic.Class97
