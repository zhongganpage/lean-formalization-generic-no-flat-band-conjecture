import PeriodicAcoustic.Class38LayeredExample
import PeriodicAcoustic.Class38LayeredDegreeTwoNoFlat

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- At fixed positive horizontal conductivity every sufficiently high
travelling frequency gives an all-energy no-flat-band example. -/
theorem degreeTwoExampleField_noFlat_of_large_frequency (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ N₀ : ℕ, ∀ N : ℤ, N₀ ≤ N.natAbs → ∀ E : ℝ, ¬ Flat (degreeTwoExampleField B₀ N) E := by
  obtain ⟨N₀,ε,hε,h⟩ :=
    stationaryField_noFlat_degreeTwo_of_layered_highSupport (a := 1/100) (A := 199/100) (M := 49/(100*B₀))
      (by norm_num) (by norm_num) (by positivity)
      (fun _ => B₀) Class36.layerExampleTransverse contDiff_const degreeTwoExampleTransverse_smooth
      (fun _ => hB₀) (fun z => zero_lt_one.trans_le (Class36.layerExampleTransverse_floor z))
  refine ⟨N₀,fun N hN E => ?_⟩
  have hγ : ‖firstChannelEnvelopeL2 (degreeTwoExampleGamma B₀ N)‖ ≤ 49/(100*B₀) :=
    (degreeTwoExampleGamma_l2_norm B₀ hB₀ N).le
  have hfactor (y : TransverseCell) :
      ‖axialSliceFourierCoeff (degreeTwoExampleProfile N) y 2 -
        (B₀ : ℂ)*degreeTwoExampleGamma B₀ N (y 0)‖ ≤ ε := by
    rw [degreeTwoExampleProfile_second_slice_factor B₀ hB₀.ne' N y,sub_self,norm_zero]
    exact hε.le
  have ho := h (degreeTwoExampleProfile N) 0 N.natAbs (degreeTwoExampleGamma B₀ N)
    (degreeTwoExampleProfile_smooth N) (fun x => (degreeTwoExampleProfile_bounds N x).1)
    (fun x => (degreeTwoExampleProfile_bounds N x).2) (degreeTwoExampleProfile_axial_degree N)
    hN (by simp) (degreeTwoExampleGamma_summable B₀ N) hγ
    (fun _ hq => degreeTwoExampleGamma_fourierCoeff_eq_zero_below B₀ (le_refl N.natAbs) hq)
    hfactor E
  have hz : (![0,0] : TransversePhase) = 0 := by
    funext i
    fin_cases i <;> rfl
  simpa only [hz,degreeTwoExampleField] using ho

/-- At the slice of contrast 99, the antiperiodic scalar ratio for the
odd axial labels exceeds one at every positive height. -/
theorem degreeTwoExample_oddScalarComparison_gt_one (τ : ℝ) (hτ : 0 < τ) :
    1 < ((2*Real.pi)^2+τ^2)/(2*(2*Real.pi)*τ)*(Real.log 99/4) := by
  have he : ((2*Real.pi)^2+τ^2)/(2*(2*Real.pi)*τ) =
      (Real.pi^2+(τ/2)^2)/(2*Real.pi*(τ/2)) := by
    field_simp [Real.pi_ne_zero,hτ.ne']
  rw [he]
  exact Class36.layerExample_antiperiodic_scalar_ratio_gt_one (τ/2) (div_pos hτ (by norm_num))

end PeriodicAcoustic.Class38

