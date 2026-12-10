import PeriodicAcoustic.Class60Class49Directions
import PeriodicAcoustic.Class60Class49LineCompression
import PeriodicAcoustic.Class60Class49LineMass

/-! The original Class 49 coefficient passes the full Class 60 line
tests by restoring the positive axial tail from Class 59. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

/-- Each actual benchmark line has the common full-domain
divided signed gap `1 / 25`. -/
theorem class49_full_signed_line_test (k : Fin 5) (u : formGraph 0) :
    (1/25 : ℝ) * ‖formGraphValue 0 u‖ ^ 2 ≤
      stationarySignedFourierForm (stationaryLineAverage Class49.tensor (Class59.resonantShift k))
        (1 / 2) Class59.theta (mFourierCoeff (formGraphValue 0 u)) :=
  stationarySignedFourierForm_lower_of_finite_tests _ _ _ _ (by norm_num [Class59.theta])
    (class49_stationarySignedFiniteForm_line_lower k class49_mass_le_retainedGap_add_axialExteriorTail) u

private theorem isUnit_pencil_congr_field {A B : Field} (h : A = B)
    (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) (z : Fin 3 → ℂ) :
    IsUnit (complexFormPencil A hA E z) ↔ IsUnit (complexFormPencil B hB E z) := by
  subst B
  rfl

/-- The literal Class 49 tensor satisfies the stationary line criterion,
so its actual weak pencil is invertible uniformly in the transverse
phase beyond one physical energy. -/
theorem exists_class49_isUnit_highEnergy_all_transverse :
    ∃ E₀ : ℝ, ∀ E ≥ E₀, ∀ β : Fin 2 → ℝ,
      IsUnit (complexFormPencil Class49.tensor.field Class49.tensor.boundedField E
        (normalizedStationaryPhase (1 / 2) Class59.theta β)) := by
  obtain ⟨E₀, hE₀⟩ := exists_stationaryTensor_isUnit_physical_highEnergy_of_effective_line_tests
    Class49.tensor class49TransverseIdentity class49TransverseIdentity_symm class49TransverseIdentity_pos
    class49_axial_pos (1 / 2) Class59.theta (1 / 25) (by norm_num [Class59.theta]) (by norm_num)
    (fun q hq he => by
      obtain ⟨k, hk⟩ := class49_effective_transverse_direction q hq he
      refine ⟨Class59.resonantShift k, class49_resonantShift_ne_zero k, ?_, class49_full_signed_line_test k⟩
      rcases hk with rfl | rfl <;> simp only [transverseDet, Pi.neg_apply] <;> ring)
    (fun h _ => (class49_resonantShift_ne_zero 4 (h _ class49_vertical_effective)).elim)
  refine ⟨E₀, fun E hE β => ?_⟩
  exact (isUnit_pencil_congr_field stationaryTensor_class49_field _ _ E
    (normalizedStationaryPhase (1 / 2) Class59.theta β)).mp (hE₀ E hE β)

end PeriodicAcoustic.Class60
