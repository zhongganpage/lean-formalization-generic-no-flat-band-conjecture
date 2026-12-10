import PeriodicAcoustic.BalancedCrossingOverlap
import PeriodicAcoustic.BalancedFlatStationarity
/-! A stationary complement state at a flat crossing satisfies the opposite-phase overlap bound. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark158

open Inertia.R159 Class43
open private etaFloor etaFloor_pos from PeriodicAcoustic.EtaBalancedRayReduction

attribute [local instance] circleHaarMeasureSpace

theorem etaBalanced_flat_crossing_overlap (η : ℝ) (hη : |η| < 1)
    (negative : Bool) (b E : ℝ) (hE : E = 2*b^2) (hflat : Flat (etaField η) E) :
    ∃ u : FormVector (etaBalancedPhase negative b),
      ‖u.val‖ = 1 ∧ u.val ∈ (etaBalancedPlaneSpace negative)ᗮ ∧
      (∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val) ∧
      inner ℂ u.val (etaBalancedVelocity η negative u) = 0 ∧
      let δ := etaBalancedComplementReserve η
      let weight := ‖realFibreSpectralShellProjection (etaField η) (etaField_bounded η)
        (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η)
        (-etaBalancedPhase negative b) E E u.val‖^2
      δ ≤ E ∧ ‖∫ x : Cell, (u.val x)^2‖^2 ≤ weight ∧ weight ≤ (E - δ) / (2*E - δ) := by
  obtain ⟨u,hu,hD,he,hs⟩ := etaBalanced_stationary_complement_of_flat hη hflat negative b
  have hs' : (inner ℂ u.val (etaBalancedVelocity η negative u)).re = 0 := by rw [hs, Complex.zero_re]
  exact ⟨u,hu,hD,he,hs,etaBalanced_stationary_crossing_overlap η hη negative b E hE u hu hD he hs'⟩


end PeriodicAcoustic.Remark158
