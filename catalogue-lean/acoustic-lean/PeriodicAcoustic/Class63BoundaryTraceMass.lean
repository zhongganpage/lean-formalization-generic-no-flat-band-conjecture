import PeriodicAcoustic.Class63WeightedBoundaryTrace
import PeriodicAcoustic.Class56TraceInverseBounds

/-! Exact four-row mass measured by the normalized boundary trace. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class63

attribute [local instance] circleHaarMeasureSpace

theorem axialL2Projection_weightedAxialTrace (F : Finset ℤ) (w : ℤ → ℝ)
    (r : ℤ) (f : CellL2) : axialL2Projection r (weightedAxialTrace F w f) =
      if r ∈ F then (w r : ℂ) • axialL2Projection r f else 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  have hs (c : ℂ) (g : CellL2) : mFourierCoeff (c • g : CellL2) n = c*mFourierCoeff g n := by
    rw [← coefficientCLM_apply n,map_smul,smul_eq_mul,coefficientCLM_apply]
  have hz : mFourierCoeff (0 : CellL2) n = 0 := by rw [← coefficientCLM_apply,map_zero]
  simp only [mFourierBasis_repr]
  by_cases hr : r ∈ F
  · rw [ite_eq_left hr,hs]
    simp only [axialL2Projection_coeff,weightedAxialTrace_coeff]
    by_cases hn : n 0 = r <;> simp [hn,hr]
  · rw [ite_eq_right hr,hz,axialL2Projection_coeff,weightedAxialTrace_coeff]
    by_cases hn : n 0 = r <;> simp [hn,hr]

theorem norm_sq_graphTailTrace_sum (u : formGraph 0) : ‖graphTailTrace u‖^2 =
    ∑ r ∈ tailBoundaryAxialRows, axialTraceWeight r * ‖axialL2Projection r (formGraphValue 0 u)‖^2 := by
  rw [← (axialL2Projection_norm_hasSum (graphTailTrace u)).tsum_eq,tsum_eq_sum]
  · apply Finset.sum_congr rfl
    intro r hr
    simp only [graphTailTrace,ContinuousLinearMap.comp_apply,tailTraceSqrt,
      axialL2Projection_weightedAxialTrace,ite_eq_left hr,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (axialTraceWeight_pos _).le]
  · intro r hr
    simp [graphTailTrace,ContinuousLinearMap.comp_apply,tailTraceSqrt,
      axialL2Projection_weightedAxialTrace,hr]

theorem norm_sq_graphTailTrace (u : formGraph 0) : ‖graphTailTrace u‖^2 =
    (39/20:ℝ)*Class56.referenceRowMass (-4) u+(67/50:ℝ)*Class56.referenceRowMass (-3) u+
      (67/50:ℝ)*Class56.referenceRowMass 2 u+(39/20:ℝ)*Class56.referenceRowMass 3 u := by
  rw [norm_sq_graphTailTrace_sum]
  norm_num [tailBoundaryAxialRows,axialTraceWeight,Class56.referenceRowMass,Finset.sum_insert]
  abel

end PeriodicAcoustic.Class63
