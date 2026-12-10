import PeriodicAcoustic.GroundEnergyEnvelope
import PeriodicAcoustic.PeriodicGroundCompactness

/-! The derivative formula for the actual lowest periodic ground energy,
using simplicity and compactness of the scalar circle form. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark066

open Class18
open private groundEigen_nonconstant_has_momentum from PeriodicAcoustic.PeriodicGround

theorem normalizedCircleGroundEnergy_hasDerivAt {a : ℝ} (ha : 0 < a)
    (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph) (hu : IsNormalizedCircleGroundState a V u) :
    HasDerivAt (fun b => normalizedCircleGroundEnergy b V) (‖frozenCircleMomentum u‖ ^ 2) a := by
  apply normalizedCircleGroundEnergy_hasDerivAt_of_kinetic_unique_of_compact ha V u hu
  · intro v hv
    exact normalizedCircleGroundEnergy_unique_kinetic ha V u v hu.1 hv.1 hu.2 hv.2
  · exact normalizedCircleGroundEnergy_minimizing_subsequence ha V

theorem normalizedCircleGroundEnergy_deriv_eq_kinetic {a : ℝ} (ha : 0 < a)
    (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph) (hu : IsNormalizedCircleGroundState a V u) :
    deriv (fun b => normalizedCircleGroundEnergy b V) a = ‖frozenCircleMomentum u‖ ^ 2 :=
  (normalizedCircleGroundEnergy_hasDerivAt ha V u hu).deriv

/-- For a nonconstant potential the actual ground branch has the positive
kinetic derivative at every positive stiffness. -/
theorem normalizedCircleGroundEnergy_has_positive_derivative {a : ℝ} (ha : 0 < a)
    (V : C(UnitAddCircle,ℝ)) (hV : ∃ x y, V x ≠ V y) :
    ∃ u : frozenCircleGraph, IsNormalizedCircleGroundState a V u ∧
      HasDerivAt (fun b => normalizedCircleGroundEnergy b V) (‖frozenCircleMomentum u‖ ^ 2) a ∧
        0 < ‖frozenCircleMomentum u‖ ^ 2 := by
  obtain ⟨u, hunit, _, heq⟩ := normalizedCircleGroundEnergy_attained ha V
  have hu : IsNormalizedCircleGroundState a V u := ⟨hunit, heq⟩
  exact ⟨u, hu, normalizedCircleGroundEnergy_hasDerivAt ha V u hu,
    sq_pos_of_pos (norm_pos_iff.mpr (groundEigen_nonconstant_has_momentum ha V hV u hunit heq))⟩

end PeriodicAcoustic.Remark066

