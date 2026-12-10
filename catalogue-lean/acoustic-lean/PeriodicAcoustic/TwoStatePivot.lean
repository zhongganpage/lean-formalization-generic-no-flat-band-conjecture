import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! The exact invertible pivot and vanishing Schur correction in a two-state reduction. -/

namespace PeriodicAcoustic.Remark154

/-- In a basis aligned with the coupling, its size `r` is real and positive. -/
def twoStatePivot (r b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (r : ℂ); (r : ℂ), (b : ℂ)]

noncomputable def twoStatePivotInverse (r b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(b : ℂ)/(r : ℂ)^2, (r : ℂ)⁻¹; (r : ℂ)⁻¹, 0]

theorem twoStatePivot_det (r b : ℝ) : (twoStatePivot r b).det = -(r : ℂ)^2 := by
  rw [twoStatePivot, Matrix.det_fin_two]
  simp [pow_two]

theorem twoStatePivotInverse_zero_second (r b : ℝ) : twoStatePivotInverse r b 1 1 = 0 := rfl

theorem twoStatePivot_mul_inverse {r : ℝ} (hr : r ≠ 0) (b : ℝ) :
    twoStatePivot r b * twoStatePivotInverse r b = 1 := by
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, twoStatePivot, twoStatePivotInverse, hz]
  all_goals field_simp [hz]; ring

theorem twoStatePivot_inverse_mul {r : ℝ} (hr : r ≠ 0) (b : ℝ) :
    twoStatePivotInverse r b * twoStatePivot r b = 1 := by
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, twoStatePivot, twoStatePivotInverse, hz]
  all_goals field_simp [hz]; ring

/-- Coupling to the eliminated pair through the second coordinate only creates no correction. -/
theorem twoStatePivot_no_correction {ι : Type*}
    (r b : ℝ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hB : ∀ i, B i 0 = 0) (hC : ∀ j, C 0 j = 0) :
    (B * twoStatePivotInverse r b) * C = 0 := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, twoStatePivotInverse, hB, hC]


end PeriodicAcoustic.Remark154
