import PeriodicAcoustic.Class69ScalarFloquet

/-! The frozen real scalar channel has a quantitative return estimate
at the common complex phase, uniform in its real monodromy trace. -/

noncomputable section

open Matrix
open scoped Matrix

namespace PeriodicAcoustic.Class18

open Class69

def frozenSourceMultiplier : ℂ := Complex.I * (Real.exp (-1) : ℂ)

def frozenBoundaryGap : ℝ := 1-Real.exp (-1)^2

theorem frozenBoundaryGap_pos : 0 < frozenBoundaryGap := by
  have h := Real.exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num)
  unfold frozenBoundaryGap
  nlinarith only [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+Real.exp (-1))]

def frozenBoundaryMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.map Complex.ofReal-frozenSourceMultiplier • 1

theorem frozenBoundaryMatrix_real_det
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) :
    (frozenBoundaryMatrix M).det.re = frozenBoundaryGap := by
  rw [frozenBoundaryMatrix,complexifiedMonodromy_det_sub,hM]
  simp only [frozenSourceMultiplier,frozenBoundaryGap,pow_two,Complex.add_re,Complex.sub_re,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,zero_sub,sub_zero,one_mul,zero_add]
  ring

theorem frozenBoundaryMatrix_det_lower
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) :
    frozenBoundaryGap ≤ ‖(frozenBoundaryMatrix M).det‖ := by
  rw [← frozenBoundaryMatrix_real_det M hM]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

private theorem frozenBoundaryMatrix_entry_le
    (M : Matrix (Fin 2) (Fin 2) ℝ) (B : ℝ) (hB : ∀ i j, |M i j| ≤ B) (i j : Fin 2) :
    ‖frozenBoundaryMatrix M i j‖ ≤ B+Real.exp (-1) := by
  have hLambda : ‖frozenSourceMultiplier‖ = Real.exp (-1) := by
    rw [frozenSourceMultiplier,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hI : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  rw [frozenBoundaryMatrix,Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using hB i j
  · rw [norm_mul,hLambda]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hI

/-- Any solution of the finite boundary system is controlled by the
inhomogeneous boundary defect through an explicit common denominator. -/
theorem frozenBoundaryMatrix_solution_bound
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1)
    (B : ℝ) (hB : ∀ i j, |M i j| ≤ B)
    (u r : Fin 2 → ℂ) (hr : frozenBoundaryMatrix M *ᵥ u = r)
    (i : Fin 2) :
    ‖u i‖ ≤ ((B+Real.exp (-1))/frozenBoundaryGap)*(‖r 0‖+‖r 1‖) := by
  let K := frozenBoundaryMatrix M
  have h₀ : K.det*u 0 = K 1 1*r 0-K 0 1*r 1 := by
    rw [← hr]
    simp only [Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,K]
    ring
  have h₁ : K.det*u 1 = K 0 0*r 1-K 1 0*r 0 := by
    rw [← hr]
    simp only [Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,K]
    ring
  have hK (i j : Fin 2) : ‖K i j‖ ≤ B+Real.exp (-1) :=
    frozenBoundaryMatrix_entry_le M B hB i j
  have hProd : ‖K.det*u i‖ ≤ (B+Real.exp (-1))*(‖r 0‖+‖r 1‖) := by
    rw [mul_add]
    fin_cases i
    · change ‖K.det*u 0‖ ≤ _
      rw [h₀]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hK 1 1) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hK 0 1) (norm_nonneg _))
    · change ‖K.det*u 1‖ ≤ _
      rw [h₁]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul,add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right (hK 1 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hK 0 0) (norm_nonneg _))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ frozenBoundaryGap_pos).mpr
  calc
    _ ≤ ‖u i‖*‖K.det‖ := mul_le_mul_of_nonneg_left (frozenBoundaryMatrix_det_lower M hM) (norm_nonneg _)
    _ = ‖K.det*u i‖ := by rw [norm_mul,mul_comm]
    _ ≤ _ := hProd

end PeriodicAcoustic.Class18
