import PeriodicAcoustic.Class39ShellMatrixParseval
import PeriodicAcoustic.Class36SliceEnvelope

/-! The normalized transverse measure makes the Parseval mass uniformly
bounded under uniform bounds on the axial slice coefficients. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators Classical

namespace PeriodicAcoustic.Class39

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem transverse_norm_toLp_le (f : C(TransverseCell,ℂ)) :
    ‖f.toLp 2 volume ℂ‖ ≤ ‖f‖ := by
  let T := ContinuousMap.toLp 2 (volume : Measure TransverseCell) ℂ
    (α := TransverseCell) (E := ℂ)
  have hT : ‖T‖ ≤ 1 := by
    simpa only [T,measureUnivNNReal,measure_univ,ENNReal.toNNReal_one,NNReal.coe_one,Real.one_rpow]
      using (ContinuousMap.toLp_norm_le (𝕜 := ℂ) (E := ℂ) (p := 2) (volume : Measure TransverseCell))
  exact (T.le_opNorm f).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg f))

/-- A finite matrix has a uniform coefficient mass bound if each axial
slice of its principal and scalar coefficients has a uniform sup bound. -/
theorem tsum_omittedShellMatrixCoefficientMass_le (N : ℕ) (z : ℂ) (d U : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U) (rows : Finset ℤ) {D V : ℝ}
    (hD₀ : 0 ≤ D) (hV₀ : 0 ≤ V)
    (hD : ∀ j, axialSliceEnvelope d hd j ≤ D)
    (hV : ∀ j, axialSliceEnvelope U hU j ≤ V) :
    (∑' q, shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z d U) q) ≤
      ∑ r ∈ rows, ∑ s ∈ rows,
        (‖class39ShiftedAxialMomentum z r * class39ShiftedAxialMomentum z s‖*D+V)^2 := by
  rw [(omittedShellMatrixCoefficientMass_hasSum N z d U hd hU rows).tsum_eq]
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro s _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  refine (transverse_norm_toLp_le _).trans ?_
  unfold omittedShellMatrixEnvelope
  split_ifs
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hD (r-s)) (norm_nonneg _)) (hV (r-s))
  · rw [norm_zero]
    exact add_nonneg (mul_nonneg (norm_nonneg _) hD₀) hV₀

end PeriodicAcoustic.Class39
