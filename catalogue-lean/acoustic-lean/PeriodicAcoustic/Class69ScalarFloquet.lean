import PeriodicAcoustic.Class69Monodromy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Scalar zero-kernel criterion for every separated channel with real
axial flux system, at the common source Bloch phase. -/

open Matrix Complex
open scoped Matrix

namespace PeriodicAcoustic.Class69

theorem sourceBlochMultiplier_eq :
    Complex.exp (((Real.pi : ℂ)/2 + Complex.I)*Complex.I) =
      Complex.I * (Real.exp (-1) : ℂ) := by
  rw [add_mul,Complex.I_mul_I,Complex.exp_add,Complex.exp_pi_div_two_mul_I]
  congr 1
  simpa only [Complex.ofReal_neg,Complex.ofReal_one] using (Complex.ofReal_exp (-1)).symm

/-- For the real first-order scalar flux system, the fundamental
determinant is exactly one at every time. -/
theorem realScalarFundamental_det_eq_one
    (invAxial potential : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hInitial : F 0 = 1)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (invAxial t * F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (potential t * F t 0 j) t) (t : ℝ) :
    (F t).det = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun r => (F r).det) 0 s := by
    have h := ((hValue s 0).mul (hFlux s 1)).sub ((hValue s 1).mul (hFlux s 0))
    rw [show (fun r => (F r).det) =
      fun r => F r 0 0 * F r 1 1 - F r 0 1 * F r 1 0 from
        funext (fun r => Matrix.det_fin_two (F r))]
    have hCoeff :
        invAxial s * F s 1 0 * F s 1 1 + F s 0 0 * (potential s * F s 0 1) -
          (invAxial s * F s 1 1 * F s 1 0 + F s 0 1 * (potential s * F s 0 0)) = 0 := by
      ring
    rw [hCoeff] at h
    exact h
  have ht := is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa only [hInitial,Matrix.det_one] using ht

/-- No separated scalar channel with a real axial flux fundamental
matrix supports the common multiplier of the physical source phase. -/
theorem scalarFluxBlochInitial_eq_zero
    (invAxial potential : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hInitial : F 0 = 1)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (invAxial t * F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (potential t * F t 0 j) t)
    (u : Fin 2 → ℂ)
    (hBloch : (F 1).map Complex.ofReal *ᵥ u =
      Complex.exp (((Real.pi : ℂ)/2 + Complex.I)*Complex.I) • u) : u = 0 := by
  let μ := Complex.I * (Real.exp (-1) : ℂ)
  let K := (F 1).map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hDet : K.det ≠ 0 := monodromy_det_sub_i_exp_neg_one_ne_zero (F 1)
    (realScalarFundamental_det_eq_one invAxial potential F hInitial hValue hFlux 1)
  have hUnit := (Matrix.isUnit_iff_isUnit_det K).mpr (isUnit_iff_ne_zero.mpr hDet)
  apply Matrix.mulVec_injective_iff_isUnit.mpr hUnit
  rw [Matrix.mulVec_zero]
  change ((F 1).map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ u = 0
  rw [sourceBlochMultiplier_eq] at hBloch
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hBloch]
  exact sub_self _

end PeriodicAcoustic.Class69
