import PeriodicAcoustic.Class63FiniteRowsDiagonal

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {ι α : Type*} [Fintype ι]

theorem norm_finiteRowsDiagonal_abs (S : Finset α) (d : α → ℝ)
    (x : SectionCoordinates ι S) :
    ‖finiteRowsDiagonal S (fun m => ((|d m| : ℝ) : ℂ)) x‖ =
      ‖finiteRowsDiagonal S (fun m => (d m : ℂ)) x‖ := by
  have h : ‖finiteRowsDiagonal S (fun m => ((|d m| : ℝ) : ℂ)) x‖^2 =
      ‖finiteRowsDiagonal S (fun m => (d m : ℂ)) x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp only [finiteRowsDiagonal_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using congrArg Real.sqrt h

private theorem finiteRowsWeight_ne_zero (d : ℝ) : ((1+|d| : ℝ)⁻¹ : ℂ) ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (1+|d| : ℝ) ≠ 0))

def finiteRowsWeightEquiv (S : Finset α) (d : α → ℝ) :
    SectionCoordinates ι S ≃L[ℂ] SectionCoordinates ι S :=
  finiteRowsDiagonalEquiv S (fun m => ((1+|d m| : ℝ)⁻¹ : ℂ)) (fun m => finiteRowsWeight_ne_zero (d m))

theorem finiteRowsWeightEquiv_symm_apply (S : Finset α) (d : α → ℝ)
    (x : SectionCoordinates ι S) (j : ι × {m // m ∈ S}) :
    (finiteRowsWeightEquiv S d).symm x j = ((1+|d j.2.val| : ℝ) : ℂ)*x j := by
  rw [finiteRowsWeightEquiv,finiteRowsDiagonalEquiv_symm_apply,inv_inv]

theorem norm_finiteRowsWeightEquiv_symm_le (S : Finset α) (d : α → ℝ)
    (x : SectionCoordinates ι S) :
    ‖(finiteRowsWeightEquiv S d).symm x‖ ≤ ‖x‖+‖finiteRowsDiagonal S (fun m => (d m : ℂ)) x‖ := by
  have h : (finiteRowsWeightEquiv S d).symm x =
      x+finiteRowsDiagonal S (fun m => ((|d m| : ℝ) : ℂ)) x := by
    apply PiLp.ext
    intro j
    rw [finiteRowsWeightEquiv_symm_apply,PiLp.add_apply,finiteRowsDiagonal_apply]
    push_cast
    ring
  rw [h,← norm_finiteRowsDiagonal_abs S d x]
  exact norm_add_le _ _

end PeriodicAcoustic.Class63
