import PeriodicAcoustic.R149LiteralTangent
import PeriodicAcoustic.R149BalancedTwoState
import PeriodicAcoustic.R149BalancedMeanZero

/-! The two literal derivative tests at the balanced two-state crossing. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Remark149

open Inertia.R159
open private signedTangent axialHarmonic_ne_zero from PeriodicAcoustic.R149LiteralTangent
open private axialHarmonic from PeriodicAcoustic.EtaBalancedRayModes

/-- Either nonzero outgoing tangent pairing rules out the specified energy
in nearby weak fibres when the two states exhaust the crossing. -/
theorem etaBalanced_escapes_of_literal_tangent_pairings (η b : ℝ) (hη : |η| < 1)
    (negative : Bool)
    (B : Module.Basis (Fin 2) ℂ
      (formPencil (etaField η) (etaField_bounded η) (etaBalancedEnergy b 0)
        (etaBalancedPhase negative b)).ker)
    (hB : ((B 0 : formGraph 0)) = phaseGraphMode 0 (0 : Index))
    (hne : inner ℂ (formGraphValue 0 (B 1)) (axialTangentOutput η) ≠ 0 ∨
        inner ℂ (formGraphValue 0 (B 1)) (angularTangentOutput η b (1 / Real.sqrt 2)) ≠ 0) :
    ∃ d : Phase, ∀ᶠ s : ℝ in 𝓝[≠] 0,
      ¬ Present (etaField η) (etaBalancedPhase negative b+s • d) (etaBalancedEnergy b 0) := by
  rcases hne with h | h
  · refine ⟨![1,0,0], etaBalanced_eventually_omits_of_two_state_tangent η b hη negative _ B hB
      _ ?_ (eta_constant_plane_axial_pairing η b negative (B 1)) h⟩
    simpa [Pi.zero_apply] using eta_constant_plane_axial_derivative η b negative (0 : Index)
  · let q := 1 / Real.sqrt 2
    refine ⟨signedTangent negative q, etaBalanced_eventually_omits_of_two_state_tangent η b hη negative
      _ B hB _ ?_ (eta_constant_plane_angular_pairing η b q negative (B 1)) h⟩
    simpa [axialHarmonic_ne_zero, neg_ne_zero.mpr axialHarmonic_ne_zero] using
      eta_constant_plane_tangent_derivative η b q negative (0 : Index)

/-- The paper's hypothesis is the dimension of the mean-zero space.
The constant state provides its missing independent direction. -/
theorem etaBalanced_escapes_of_meanZero_tangent_pairings (η b : ℝ) (hη : |η| < 1)
    (negative : Bool)
    (hDim : Module.finrank ℂ (etaBalancedMean η b negative).ker = 1)
    (φ : (etaBalancedMean η b negative).ker) (hφ : φ ≠ 0)
    (hne : inner ℂ (formGraphValue 0 ((φ : etaBalancedKernel η b negative) : formGraph 0))
        (axialTangentOutput η) ≠ 0 ∨
      inner ℂ (formGraphValue 0 ((φ : etaBalancedKernel η b negative) : formGraph 0))
        (angularTangentOutput η b (1 / Real.sqrt 2)) ≠ 0) :
    ∃ d : Phase, ∀ᶠ s : ℝ in 𝓝[≠] 0,
      ¬ Present (etaField η) (etaBalancedPhase negative b+s • d) (etaBalancedEnergy b 0) := by
  obtain ⟨B, hB₀, hB₁⟩ := etaBalanced_basis_of_meanZero_finrank_one η b hη negative hDim φ hφ
  exact etaBalanced_escapes_of_literal_tangent_pairings η b hη negative B hB₀ (by rwa [hB₁])

end PeriodicAcoustic.Remark149
