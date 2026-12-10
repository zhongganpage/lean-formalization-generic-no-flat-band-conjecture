import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Reciprocal roots of complex polynomials, with exact multiplicities. -/

noncomputable section

open Polynomial

namespace PeriodicAcoustic.Class37

private theorem eval_reverse_inv_eq_zero_iff {K : Type*} [Field K]
    (p : K[X]) {r : K} (hr : r ≠ 0) :
    p.reverse.eval r⁻¹ = 0 ↔ p.eval r = 0 := by
  let := invertibleOfNonzero hr
  simpa only [eval₂_id,invOf_eq_inv] using
    (eval₂_reverse_eq_zero_iff (RingHom.id K) r p)

private theorem reverse_X_sub_C_of_ne_zero {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    (X-C r).reverse = C (-r)*(X-C r⁻¹) := by
  have hOne : (1 : K[X]).reverse = 1 := by simpa using reverse_C (1 : K)
  have hX : (X : K[X]).reverse = 1 := by simpa only [one_mul,hOne] using reverse_mul_X (1 : K[X])
  rw [sub_eq_add_neg,← map_neg C,reverse_add_C,hX,natDegree_X,pow_one,mul_sub,← C_mul]
  rw [neg_mul,mul_inv_cancel₀ hr]
  simp only [map_neg,map_one]
  ring

private theorem reverse_pow_of_field {K : Type*} [Field K] (p : K[X]) (m : ℕ) :
    (p^m).reverse = p.reverse^m := by
  induction m with
  | zero => simpa using reverse_C (1 : K)
  | succ m hm => simp only [pow_succ,reverse_mul_of_domain,hm]

/-- Reversing the coefficients carries a nonzero root to its inverse
with the same multiplicity. This also holds for zero polynomials. -/
theorem rootMultiplicity_reverse_inv {K : Type*} [Field K] (p : K[X]) {r : K} (hr : r ≠ 0) :
    p.reverse.rootMultiplicity r⁻¹ = p.rootMultiplicity r := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨q,hq,hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp r
  let m := p.rootMultiplicity r
  have hqev : ¬IsRoot q r := fun h => hn ((dvd_iff_isRoot).mpr h)
  have hrev : ¬IsRoot q.reverse r⁻¹ := fun h => hqev ((eval_reverse_inv_eq_zero_iff q hr).mp h)
  have hnC : C ((-r)^m) ≠ (0 : K[X]) := C_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr hr))
  have hnPow : (X-C r⁻¹)^m ≠ (0 : K[X]) := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hnQ : q.reverse ≠ 0 := fun h => hrev (by simp [h,IsRoot])
  have heq : p.reverse = C ((-r)^m) * (X-C r⁻¹)^m * q.reverse := by
    rw [show p.reverse = ((X-C r)^m*q).reverse from congrArg reverse hq]
    simp only [reverse_mul_of_domain,reverse_pow_of_field,reverse_X_sub_C_of_ne_zero hr,mul_pow,C_pow]
  calc
    p.reverse.rootMultiplicity r⁻¹ =
        (C ((-r)^m) * (X-C r⁻¹)^m * q.reverse).rootMultiplicity r⁻¹ := congrArg _ heq
    _ = m := by
      rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hnC hnPow) hnQ),
        rootMultiplicity_mul (mul_ne_zero hnC hnPow),rootMultiplicity_X_sub_C_pow,
        rootMultiplicity_eq_zero hrev]
      simp [rootMultiplicity_eq_zero,pow_ne_zero _ (neg_ne_zero.mpr hr)]

/-- Reverse the coefficients and conjugate them. -/
def reciprocalStar (p : ℂ[X]) : ℂ[X] := p.reverse.map (starRingEnd ℂ)

/-- Reversal followed by conjugation sends a root to its conjugate
inverse, preserving its exact multiplicity. -/
theorem rootMultiplicity_reciprocalStar (p : ℂ[X]) {r : ℂ} (hr : r ≠ 0) :
    (reciprocalStar p).rootMultiplicity (star r)⁻¹ = p.rootMultiplicity r := by
  have hinj : Function.Injective (starRingEnd ℂ) := star_injective
  calc
    (reciprocalStar p).rootMultiplicity (star r)⁻¹ =
        (p.reverse.map (starRingEnd ℂ)).rootMultiplicity ((starRingEnd ℂ) r⁻¹) := by
      rw [reciprocalStar,starRingEnd_apply,star_inv₀]
    _ = p.reverse.rootMultiplicity r⁻¹ := (eq_rootMultiplicity_map (p := p.reverse) hinj r⁻¹).symm
    _ = p.rootMultiplicity r := rootMultiplicity_reverse_inv p hr

end PeriodicAcoustic.Class37
