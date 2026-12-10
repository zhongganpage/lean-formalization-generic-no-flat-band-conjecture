import PeriodicAcoustic.Class59PositiveTail

/-! Integrating each exterior axial row in the physical transverse cell
gives its exact graph tail mass. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

open Class37

attribute [local instance] circleHaarMeasureSpace

private theorem sectorForcing_sq_integrable (r : ℤ) (f : CellL2) :
    Integrable (fun y : Class43.TransverseCell => ‖transverseSectorForcing r f y‖^2) volume := by
  simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using
    (L2.integrable_inner (𝕜 := ℂ) (transverseSectorForcing r f) (transverseSectorForcing r f)).re

private theorem integral_sectorForcing_sq (r : ℤ) (f : CellL2) :
    (∫ y : Class43.TransverseCell, ‖transverseSectorForcing r f y‖^2) =
      ‖axialL2Projection r f‖^2 := by
  rw [← norm_transverseSectorForcing, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem axialExteriorPhysicalTail_integrable (J : Finset ℤ) (width : ℤ) (f : CellL2) :
    Integrable (fun y : Class43.TransverseCell =>
      ∑ n ∈ J, if n < -width ∨ width ≤ n then
        (1/25 : ℝ) * |axialMomentumReal n| * ‖transverseSectorForcing n f y‖^2 else 0) volume := by
  apply integrable_finsetSum
  intro n _
  split
  · exact (sectorForcing_sq_integrable n f).const_mul _
  · exact integrable_zero _ _ _

theorem integral_axialExteriorPhysicalTail (J : Finset ℤ) (width : ℤ) (f : CellL2) :
    (∫ y : Class43.TransverseCell,
      ∑ n ∈ J, if n < -width ∨ width ≤ n then
        (1/25 : ℝ) * |axialMomentumReal n| * ‖transverseSectorForcing n f y‖^2 else 0) =
      ∑ n ∈ J, if n < -width ∨ width ≤ n then axialTailTerm f n else 0 := by
  rw [integral_finsetSum J (fun n _ => ?_)]
  · apply Finset.sum_congr rfl
    intro n _
    by_cases h : n < -width ∨ width ≤ n
    · simp only [ite_eq_left h, integral_const_mul, integral_sectorForcing_sq, axialTailTerm]
    · simp [h]
  · split
    · exact (sectorForcing_sq_integrable n f).const_mul _
    · exact integrable_zero _ _ _

end PeriodicAcoustic.Class59
