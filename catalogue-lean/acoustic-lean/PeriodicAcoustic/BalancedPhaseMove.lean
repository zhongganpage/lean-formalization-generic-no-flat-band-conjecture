import PeriodicAcoustic.BalancedVelocityCore
import PeriodicAcoustic.FormGraphShift

/-! Exact physical phase displacement along the balanced angular directions. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark158

open Inertia.R159
open private mode cosWeight weakForm_eta_sum cosWeight_momentum_pair cosWeight_opposite_sum from PeriodicAcoustic.BalancedVelocityCore
set_option maxHeartbeats 400000
set_option maxRecDepth 1500

private def shiftVector {k l : Phase} (u : FormVector k) : FormVector l where
  val := u.val
  grad j := u.grad j + ((l j - k j : ℝ) : ℂ) • u.val
  grad_coeff j n := by
    rw [← coefficientCLM_apply n, map_add, map_smul]
    simp only [coefficientCLM_apply, u.grad_coeff, smul_eq_mul, momentum, Complex.ofReal_add, Complex.ofReal_sub]
    ring

private theorem shiftVector_val {k l : Phase} (u : FormVector k) :
    (shiftVector (l := l) u).val = u.val := rfl

private theorem shiftVector_grad {k l : Phase} (u : FormVector k) (j : Fin 3) :
    (shiftVector (l := l) u).grad j = u.grad j + ((l j - k j : ℝ) : ℂ) • u.val := rfl

private theorem shifted_cos_term {k : Phase} (η s : ℝ) (j : Fin 3) (hj : mode j = 0)
    (v u : FormVector k) :
    inner ℂ (v.grad j + (s : ℂ) • v.val) (cosWeight η (u.grad j + (s : ℂ) • u.val)) =
      inner ℂ (v.grad j) (cosWeight η (u.grad j)) +
      (2 * (s : ℂ)) * inner ℂ v.val (cosWeight η (u.grad j)) +
      (s : ℂ)^2 * inner ℂ v.val (cosWeight η u.val) := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, cosWeight_momentum_pair η j hj v u]
  ring

def etaBalancedMove (negative : Bool) (k : Phase) (h : ℝ) : Phase :=
  k + etaBalancedPhase negative h

/-- The physical form displacement gives the literal velocity term and the scalar quadratic correction. -/
theorem etaBalancedMove_weakForm (η : ℝ) (negative : Bool) {k : Phase} (h : ℝ)
    (v u : FormVector k) :
    weakForm (etaField η) (shiftVector (l := etaBalancedMove negative k h) v)
        (shiftVector (l := etaBalancedMove negative k h) u) = weakForm (etaField η) v u +
      (h : ℂ) * inner ℂ v.val (etaBalancedVelocity η negative u) +
      (2 * (h : ℂ)^2) * inner ℂ v.val u.val := by
  let l := etaBalancedMove negative k h
  let s : ℝ := if negative then -1 else 1
  have h0 : l 0 - k 0 = 0 := by
    change k 0 + 0 - k 0 = 0
    ring
  have h1 : l 1 - k 1 = h := by
    change k 1 + h - k 1 = h
    ring
  have h2 : l 2 - k 2 = s * h := by
    change k 2 + (if negative then -h else h) - k 2 = s*h
    cases negative <;> simp [s]
  have hs : (s : ℂ)^2 = 1 := by cases negative <;> norm_num [s]
  have hsum : inner ℂ v.val (cosWeight η u.val) + inner ℂ v.val (cosWeight (-η) u.val) =
      (2 : ℂ) * inner ℂ v.val u.val := by
    rw [← inner_add_right, cosWeight_opposite_sum, inner_smul_right]
  change weakForm (etaField η) (shiftVector (l := l) v) (shiftVector (l := l) u) = _
  rw [weakForm_eta_sum, weakForm_eta_sum]
  simp only [shiftVector_grad, h0, Complex.ofReal_zero, zero_smul, add_zero, h1, h2]
  rw [shifted_cos_term η h 1 (by decide +kernel), shifted_cos_term (-η) (s*h) 2 (by decide +kernel)]
  simp only [Complex.ofReal_mul, mul_pow, hs, one_mul]
  simp only [etaBalancedVelocity, inner_smul_right, inner_add_right]
  have hcast : (if negative = true then ((-1 : ℝ) : ℂ) else 1) = (s : ℂ) := by
    cases negative <;> norm_num [s]
  rw [hcast]
  linear_combination (h : ℂ)^2 * hsum

theorem etaBalancedMove_eigen_residual (η : ℝ) (negative : Bool) {k : Phase} (h E : ℝ)
    (u : FormVector k) (he : ∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val) :
    ∀ v : FormVector (etaBalancedMove negative k h),
      weakForm (etaField η) v (shiftVector (l := etaBalancedMove negative k h) u) =
        inner ℂ v.val
          (((E + 2 * h ^ 2 : ℝ) : ℂ) • u.val + (h : ℂ) • etaBalancedVelocity η negative u) := by
  let l := etaBalancedMove negative k h
  intro v
  let v₀ : FormVector k := shiftVector v
  have hv : (shiftVector (l := l) v₀) = v := FormVector.val_injective l
    ((shiftVector_val v₀).trans (shiftVector_val v))
  have hform := etaBalancedMove_weakForm η negative h v₀ u
  rw [hv, he, shiftVector_val] at hform
  rw [hform, inner_add_right]
  have hsm (r : ℂ) (f : CellL2) : inner ℂ v.val (r • f) = r * inner ℂ v.val f := inner_smul_right v.val f r
  rw [hsm, hsm]
  push_cast
  ring


end PeriodicAcoustic.Remark158
