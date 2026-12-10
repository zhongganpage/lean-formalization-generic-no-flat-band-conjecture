import PeriodicAcoustic.Class97GraphHullPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Interval

/-! Laurent evaluation of the literal angular coefficient table. -/

noncomputable section

open Polynomial
open scoped Matrix BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class97

open private graphVertexEntry from PeriodicAcoustic.Class97GraphHullPolynomial

/-- The source angular profile as a Laurent polynomial on the circle. -/
def graphAngularValue (z : ℂ) : ℂ :=
  z^(-2 : ℤ) * graphAngularProfilePolynomial.eval z

theorem graphAngularValue_eq_real {z : ℂ} (hz : z * conj z = 1) :
    graphAngularValue z = ((3 + z.re/10 + (z^2).im/10 : ℝ) : ℂ) := by
  have hnz : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hConj : conj z = z⁻¹ :=
    mul_left_cancel₀ hnz (hz.trans (mul_inv_cancel₀ hnz).symm)
  have hIm (w : ℂ) : (w.im : ℂ) = (-Complex.I/2)*(w-conj w) := by
    rw [Complex.im_eq_sub_conj, div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
    ring
  simp only [graphAngularValue, graphAngularProfilePolynomial, eval_add, eval_monomial,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.re_eq_add_conj,
    hIm, map_pow, hConj, zpow_neg]
  field_simp [hnz]
  ring

theorem graphAngularLaurentCoeff_eval_intRange {r z : ℂ} (hr : r ≠ 0) (hz : z ≠ 0)
    (a b : ℕ) (L U : ℤ) (hL : L ≤ -(b : ℤ)-2) (hU : (a : ℤ)+2 ≤ U) :
    (∑ k ∈ Finset.Icc L U, graphAngularLaurentCoeff r a b k * z^k) =
      (1-r*z)^a * (1-r*z⁻¹)^b * graphAngularValue z := by
  let f (k : ℤ) := graphAngularLaurentCoeff r a b k * z^k
  have hSubset : Finset.Icc (-(b : ℤ)-2) ((a : ℤ)+2) ⊆ Finset.Icc L U := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hRestrict :
      (∑ k ∈ Finset.Icc (-(b : ℤ)-2) ((a : ℤ)+2), f k) =
        ∑ k ∈ Finset.Icc L U, f k := by
    apply Finset.sum_subset hSubset
    intro k _ hk
    have h := hk
    rw [Finset.mem_Icc] at h
    by_cases hk' : k < -(b : ℤ)-2
    · simp only [f, graphAngularLaurentCoeff_zero_below r a b k hk', zero_mul]
    · have hk'' : (a : ℤ)+2 < k := by omega
      simp only [f, graphAngularLaurentCoeff_zero_above hr a b k hk'', zero_mul]
  change (∑ k ∈ Finset.Icc L U, f k) = _
  rw [← hRestrict]
  calc
    _ = ∑ i ∈ Finset.range (a+b+5), f ((i : ℤ) - ((b+2 : ℕ) : ℤ)) := by
      symm
      apply Finset.sum_nbij'
        (fun i : ℕ => (i : ℤ) - ((b+2 : ℕ) : ℤ))
        (fun k : ℤ => (k + ((b+2 : ℕ) : ℤ)).toNat)
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro i _
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        omega
      · intro _ _
        rfl
    _ = _ := (graphAngularLaurentCoeff_eval_sum hr hz a b).trans (graphAngularCleared_eval r z hz a b)

/-- The positive axial coefficient after expansion of the graph Jacobian.
This identity uses the independent y₂ profile and its exact support. -/
theorem graphPositiveFullAngularCoeff_eval {r z w : ℂ}
    (hr : r ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (hp : 1-r*z ≠ 0) (hc : 1-r*z⁻¹ ≠ 0) :
    let p := 1-r*z
    let c := 1-r*z⁻¹
    let Q := p*c
    let J := graphVertexJacobian + ((1-r^2)/Q) • graphVertexEntry
    ∀ i j : Fin 3,
      (∑ k ∈ Finset.Icc (-5 : ℤ) 6, ∑ l ∈ Finset.Icc (-2 : ℤ) 2,
        graphPositiveFullAngularCoeff r k l i j * z^k * w^l) =
        ((graphAngularValue z * graphAngularValue w / 2) *
          (Q^3 * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
            (Q^3 * (p/c)) * (J * Jᵀ) i j)) := by
  intro p c Q J i j
  let X (k : ℤ) := graphPositiveAxialAngularCoeff r k i j
  have hW : (∑ l ∈ Finset.Icc (-2 : ℤ) 2, graphAngularLaurentCoeff r 0 0 l * w^l) =
      graphAngularValue w := by
    simpa only [pow_zero, one_mul] using
      graphAngularLaurentCoeff_eval_intRange hr hw 0 0 (-2) 2 (by omega) (by omega)
  have hSep (k : ℤ) (l : ℤ) :
      graphPositiveFullAngularCoeff r k l i j * z^k * w^l =
        (X k * z^k / 2) * (graphAngularLaurentCoeff r 0 0 l * w^l) := by
    change ((1/2) * graphAngularLaurentCoeff r 0 0 l * X k) * z^k * w^l = _
    ring
  simp_rw [hSep, ← Finset.mul_sum, hW]
  have hK : (∑ k ∈ Finset.Icc (-5 : ℤ) 6, X k * z^k) =
      graphAngularValue z * (Q^3 * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
        (Q^3 * (p/c)) * (J * Jᵀ) i j) := by
    let U := graphVertexJacobian
    let V := graphVertexEntry
    let d := (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
    let d₀ := (U * Uᵀ) i j
    let d₁ := (V * Uᵀ + U * Vᵀ) i j
    let d₂ := (V * Vᵀ) i j
    have hX (k : ℤ) :
        X k * z^k = (graphAngularLaurentCoeff r 3 3 k * z^k) * d +
          (graphAngularLaurentCoeff r 4 2 k * z^k) * d₀ +
          (graphAngularLaurentCoeff r 3 1 k * z^k) * ((1-r^2)*d₁) +
          (graphAngularLaurentCoeff r 2 0 k * z^k) * ((1-r^2)^2*d₂) := by
      change (graphAngularLaurentCoeff r 3 3 k * d + graphAngularLaurentCoeff r 4 2 k * d₀ +
        ((1-r^2)*graphAngularLaurentCoeff r 3 1 k) * d₁ +
        ((1-r^2)^2*graphAngularLaurentCoeff r 2 0 k) * d₂) * z^k = _
      ring
    simp_rw [hX, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [graphAngularLaurentCoeff_eval_intRange hr hz 3 3 (-5) 6 (by omega) (by omega),
      graphAngularLaurentCoeff_eval_intRange hr hz 4 2 (-5) 6 (by omega) (by omega),
      graphAngularLaurentCoeff_eval_intRange hr hz 3 1 (-5) 6 (by omega) (by omega),
      graphAngularLaurentCoeff_eval_intRange hr hz 2 0 (-5) 6 (by omega) (by omega)]
    have hJ : (J * Jᵀ) i j =
        d₀ + ((1-r^2)/Q)*d₁ + ((1-r^2)/Q)^2*d₂ := by
      simp only [J, d₀, d₁, d₂, U, V, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hJ]
    have hscalar (p c u h : ℂ) (hp : p ≠ 0) (hc : c ≠ 0) :
        p^3*c^3*h*d + p^4*c^2*h*d₀ + p^3*c*h*(u*d₁) + p^2*h*(u^2*d₂) =
          h*((p*c)^3*d + ((p*c)^3*(p/c))*(d₀ + (u/(p*c))*d₁ + (u/(p*c))^2*d₂)) := by
      field_simp [hp, hc]
      ring
    simpa only [pow_one, pow_zero, mul_one] using hscalar p c (1-r^2) (graphAngularValue z) hp hc
  have hAssoc (k : ℤ) : (X k * z^k / 2) * graphAngularValue w =
      (X k * z^k) * (graphAngularValue w / 2) := by ring
  simp_rw [hAssoc]
  rw [← Finset.sum_mul, hK]
  ring

end PeriodicAcoustic.Class97
