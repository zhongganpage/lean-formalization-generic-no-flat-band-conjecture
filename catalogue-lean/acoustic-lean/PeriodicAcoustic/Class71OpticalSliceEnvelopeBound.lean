import PeriodicAcoustic.Class71OpticalSliceRowsOperator

/-! A uniform summable Fourier envelope bounds the actual two-row
operator norm without requiring continuity of that operator. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class71

open Class43

attribute [local instance] circleHaarMeasureSpace

theorem opticalPointwiseSliceNorm_le_envelopes
    (a q : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
    (hU : Fin 2 → Fin 2 → ℝ) (y : TransverseCell) (hH : ∀ i j, |H y i j| ≤ hU i j) :
    opticalPointwiseSliceNorm a q H hS y ≤
      Real.sqrt (∑ i, (∑ j, hU i j*(∑' k, opticalAxialSliceCommEnvelope (a j) (q j) k))^2) := by
  let T := opticalSliceRowsOperator a q H hS y
  let P (j : Fin 2) := ∑' k, opticalAxialSliceCommEnvelope (a j) (q j) k
  let U (i : Fin 2) := ∑ j, hU i j*P j
  have hP (j : Fin 2) : 0 ≤ P j := tsum_nonneg (opticalAxialSliceCommEnvelope_nonneg (a j) (q j))
  change ‖T‖ ≤ Real.sqrt (∑ i, (U i)^2)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  have hR (i : Fin 2) : ‖T f i‖ ≤ (U i)*‖f‖ := by
    change ‖opticalSliceRowsOperator a q H hS y f i‖ ≤ _
    rw [opticalSliceRowsOperator_apply]
    calc
      _ ≤ ∑ j, ‖(H y i j : ℂ) • opticalAxialSliceCommOperator (a j) (q j) y (hS j) f‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j, (hU i j*P j)*‖f‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
        have hj := (opticalAxialSliceCommOperator (a j) (q j) y (hS j)).le_opNorm f
        exact mul_le_mul (hH i j)
          (hj.trans (mul_le_mul_of_nonneg_right
            (opticalAxialSliceCommOperator_norm_le (a j) (q j) y (hS j)) (norm_nonneg _)))
          (norm_nonneg _) ((abs_nonneg _).trans (hH i j))
      _ = _ := by rw [← Finset.sum_mul]
  have hSq : (∑ i, (U i)^2)*‖f‖^2 = (Real.sqrt (∑ i, (U i)^2)*‖f‖)^2 := by
    rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2,← hSq,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR i) 2)

end PeriodicAcoustic.Class71
