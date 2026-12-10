import PeriodicAcoustic.Class97GraphHullEvaluation
import PeriodicAcoustic.Class97GraphLiteralAxial

/-! Zero-axial Fourier coefficient table of the literal graph tensor. -/

noncomputable section

open Polynomial
open scoped Matrix BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class97

open private graphVertexEntry from PeriodicAcoustic.Class97GraphHullPolynomial
open private graphSeedDiagonal from PeriodicAcoustic.Class97GraphLiteralAxial

/-- The original constant axial diagonal in complex matrix coordinates. -/
def graphMeanDiagonal : Matrix (Fin 3) (Fin 3) ℂ :=
  graphSeedDiagonal.map Complex.ofRealHom

/-- The mean table uses Q cubed for the direct and undifferentiated
terms, Q squared for the single derivative and Q for the double derivative. -/
def graphZeroAxialAngularCoeff (r : ℂ) (k : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let U := graphVertexJacobian
  let V := graphVertexEntry
  let D := graphMeanDiagonal
  graphAngularLaurentCoeff r 3 3 k • (D + U*D*Uᵀ) +
    ((1-r^2)*graphAngularLaurentCoeff r 2 2 k) • (V*D*Uᵀ + U*D*Vᵀ) +
    ((1-r^2)^2*graphAngularLaurentCoeff r 1 1 k) • (V*D*Vᵀ)

/-- Recover the independent multiplier in the second transverse coordinate. -/
def graphZeroFullAngularCoeff (r : ℂ) (k l : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  graphAngularLaurentCoeff r 0 0 l • graphZeroAxialAngularCoeff r k

theorem graphZeroAxialAngularCoeff_zero_outside {r : ℂ} (hr : r ≠ 0) {k : ℤ}
    (hk : k < -5 ∨ 5 < k) : graphZeroAxialAngularCoeff r k = 0 := by
  rcases hk with hk|hk
  · simp [graphZeroAxialAngularCoeff,
      graphAngularLaurentCoeff_zero_below r 3 3 k (by omega),
      graphAngularLaurentCoeff_zero_below r 2 2 k (by omega),
      graphAngularLaurentCoeff_zero_below r 1 1 k (by omega)]
  · simp [graphZeroAxialAngularCoeff,
      graphAngularLaurentCoeff_zero_above hr 3 3 k (by omega),
      graphAngularLaurentCoeff_zero_above hr 2 2 k (by omega),
      graphAngularLaurentCoeff_zero_above hr 1 1 k (by omega)]

theorem graphZeroFullAngularCoeff_zero_outside {r : ℂ} (hr : r ≠ 0) {k l : ℤ}
    (h : (k < -5 ∨ 5 < k) ∨ (l < -2 ∨ 2 < l)) :
    graphZeroFullAngularCoeff r k l = 0 := by
  rcases h with hk|(hl|hl)
  · simp [graphZeroFullAngularCoeff, graphZeroAxialAngularCoeff_zero_outside hr hk]
  · simp [graphZeroFullAngularCoeff, graphAngularLaurentCoeff_zero_below r 0 0 l (by omega)]
  · simp [graphZeroFullAngularCoeff, graphAngularLaurentCoeff_zero_above hr 0 0 l (by omega)]

/-- Exact Laurent evaluation of the zero-axial table. -/
theorem graphZeroFullAngularCoeff_eval {r z w : ℂ}
    (hr : r ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (hp : 1-r*z ≠ 0) (hc : 1-r*z⁻¹ ≠ 0) :
    let p := 1-r*z
    let c := 1-r*z⁻¹
    let Q := p*c
    let J := graphVertexJacobian + ((1-r^2)/Q) • graphVertexEntry
    ∀ i j : Fin 3,
      (∑ k ∈ Finset.Icc (-5 : ℤ) 5, ∑ l ∈ Finset.Icc (-2 : ℤ) 2,
        graphZeroFullAngularCoeff r k l i j * z^k * w^l) =
        Q^3 * (graphAngularValue z * graphAngularValue w) *
          (graphMeanDiagonal + J*graphMeanDiagonal*Jᵀ) i j := by
  intro p c Q J i j
  let X (k : ℤ) := graphZeroAxialAngularCoeff r k i j
  have hW : (∑ l ∈ Finset.Icc (-2 : ℤ) 2, graphAngularLaurentCoeff r 0 0 l * w^l) =
      graphAngularValue w := by
    simpa only [pow_zero, one_mul] using
      graphAngularLaurentCoeff_eval_intRange hr hw 0 0 (-2) 2 (by omega) (by omega)
  have hSep (k l : ℤ) :
      graphZeroFullAngularCoeff r k l i j * z^k * w^l =
        (X k*z^k) * (graphAngularLaurentCoeff r 0 0 l * w^l) := by
    change (graphAngularLaurentCoeff r 0 0 l * X k) * z^k * w^l = _
    ring
  simp_rw [hSep, ← Finset.mul_sum, hW]
  have hK : (∑ k ∈ Finset.Icc (-5 : ℤ) 5, X k*z^k) =
      Q^3 * graphAngularValue z * (graphMeanDiagonal + J*graphMeanDiagonal*Jᵀ) i j := by
    let U := graphVertexJacobian
    let V := graphVertexEntry
    let D := graphMeanDiagonal
    let d₀ := (D + U*D*Uᵀ) i j
    let d₁ := (V*D*Uᵀ + U*D*Vᵀ) i j
    let d₂ := (V*D*Vᵀ) i j
    have hX (k : ℤ) :
        X k*z^k = (graphAngularLaurentCoeff r 3 3 k * z^k) * d₀ +
          (graphAngularLaurentCoeff r 2 2 k * z^k) * ((1-r^2)*d₁) +
          (graphAngularLaurentCoeff r 1 1 k * z^k) * ((1-r^2)^2*d₂) := by
      change (graphAngularLaurentCoeff r 3 3 k * d₀ +
        ((1-r^2)*graphAngularLaurentCoeff r 2 2 k) * d₁ +
        ((1-r^2)^2*graphAngularLaurentCoeff r 1 1 k) * d₂) * z^k = _
      ring
    simp_rw [hX, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [graphAngularLaurentCoeff_eval_intRange hr hz 3 3 (-5) 5 (by omega) (by omega),
      graphAngularLaurentCoeff_eval_intRange hr hz 2 2 (-5) 5 (by omega) (by omega),
      graphAngularLaurentCoeff_eval_intRange hr hz 1 1 (-5) 5 (by omega) (by omega)]
    have hJ : (graphMeanDiagonal + J*graphMeanDiagonal*Jᵀ) i j =
        d₀ + ((1-r^2)/Q)*d₁ + ((1-r^2)/Q)^2*d₂ := by
      simp only [J, d₀, d₁, d₂, U, V, D, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hJ]
    have hscalar (p c u h : ℂ) (hp : p ≠ 0) (hc : c ≠ 0) :
        p^3*c^3*h*d₀ + p^2*c^2*h*(u*d₁) + p*c*h*(u^2*d₂) =
          (p*c)^3*h*(d₀ + (u/(p*c))*d₁ + (u/(p*c))^2*d₂) := by
      field_simp [hp, hc]
    simpa only [pow_one] using hscalar p c (1-r^2) (graphAngularValue z) hp hc
  rw [← Finset.sum_mul, hK]
  ring

end PeriodicAcoustic.Class97
