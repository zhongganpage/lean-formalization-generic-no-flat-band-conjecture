import PeriodicAcoustic.Class60Class49LineTests
import PeriodicAcoustic.Class66MatchedWindow

/-! The literal Class 49 reference data for the matched line criterion. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class60

abbrev class49AxialReference : TrigTensor := axialEffectiveTensor Class49.tensor

theorem class49AxialReference_axial_floor (x : Cell) :
    (1/50 : ℝ) ≤ class49AxialReference.field x 0 0 := by
  rw [axialEffectiveTensor_field_axial]
  have h := Class49.elliptic x (![1,0,0] : Fin 3 → ℝ)
  simpa [Fin.sum_univ_succ] using h

theorem matchedField_class49_zero_eq :
    matchedField (fun x => class49AxialReference.field x 0 0) class49TransverseIdentity 0 =
      Class49.tensor.field := by
  rw [← stationaryTensor_class49_field]
  funext x i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact axialEffectiveTensor_field_axial Class49.tensor x
  · exact (stationaryTensor_field_axial_transverse _ _ _ _ _).symm
  · exact (stationaryTensor_field_transverse_axial _ _ _ _ _).symm
  · rw [stationaryTensor_field_transverse]
    simp [matchedField]

theorem class49AxialReference_line_lower (q : TransverseLattice)
    (hq : q ∈ shellSymShifts (stationaryTransverseShifts class49AxialReference)) (hq₀ : q ≠ 0)
    (F : Finset Index) (f : Index → ℂ) :
    (1/25 : ℝ)*(∑ n ∈ F, ‖f n‖^2) ≤
      stationarySignedFiniteForm (stationaryLineAverage class49AxialReference q)
        (1/2) Class59.theta F f := by
  have he := ((mem_effectiveShellShifts_iff Class49.tensor q).mp hq).resolve_left hq₀
  obtain ⟨k,hk⟩ := class49_effective_transverse_direction q hq₀ he
  have hdet (r : TransverseLattice) :
      transverseDet q r = 0 ↔ transverseDet (Class59.resonantShift k) r = 0 := by
    rcases hk with h | h
    · rw [h]
    · have hn : transverseDet (-Class59.resonantShift k) r =
          -transverseDet (Class59.resonantShift k) r := by
        simp only [transverseDet, Pi.neg_apply]
        ring
      rw [h,hn,neg_eq_zero]
  have hForm : stationarySignedFiniteForm (stationaryLineAverage class49AxialReference q)
      (1/2) Class59.theta F f =
    stationarySignedFiniteForm (stationaryLineAverage Class49.tensor (Class59.resonantShift k))
      (1/2) Class59.theta F f := by
    apply stationarySignedFiniteForm_congr_entries
    intro n hn m hm
    simp only [stationarySignedFourierEntry,stationaryLineAverage_coefficient,hdet,
      class49AxialReference,axialEffectiveTensor_coefficient]
  rw [hForm]
  exact class49_stationarySignedFiniteForm_line_lower k class49_mass_le_retainedGap_add_axialExteriorTail F f

theorem class49AxialReference_has_nonzero_shift :
    ¬ ∀ q ∈ shellSymShifts (stationaryTransverseShifts class49AxialReference), q = 0 := by
  intro h
  apply class49_resonantShift_ne_zero 4
  exact h _ ((mem_effectiveShellShifts_iff Class49.tensor _).mpr (Or.inr class49_vertical_effective))

end PeriodicAcoustic.Class66
