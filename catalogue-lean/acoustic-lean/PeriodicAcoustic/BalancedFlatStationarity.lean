import PeriodicAcoustic.BalancedStationaryWitness
import PeriodicAcoustic.EtaBalancedRayReduction
import Mathlib.Tactic

/-! A flat complement has a stationary normalized weak eigenstate at every
real phase on either balanced ray. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark158

open Inertia.R159
open private etaFloor_pos from PeriodicAcoustic.EtaBalancedRayReduction
open private weakForm_eta_sum from PeriodicAcoustic.BalancedVelocityCore
private def scaleForm {k : Phase} (s : ℂ) (u : FormVector k) : FormVector k where
  val := s • u.val
  grad j := s • u.grad j
  grad_coeff j n := by
    simp only [← coefficientCLM_apply n, map_smul, smul_eq_mul]
    rw [coefficientCLM_apply, u.grad_coeff, ← coefficientCLM_apply n u.val]
    ring

private theorem exists_normalized_complement_state {η E : ℝ} {negative : Bool} {b : ℝ}
    (h : EtaBalancedComplementPresent η E negative b) :
    ∃ u : FormVector (etaBalancedPhase negative b), ‖u.val‖ = 1 ∧
      u.val ∈ (etaBalancedPlaneSpace negative)ᗮ ∧
      ∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val := by
  obtain ⟨u,hu,hD,he⟩ := h
  let s : ℂ := (‖u.val‖⁻¹ : ℝ)
  have hs : ‖s‖ = ‖u.val‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  refine ⟨scaleForm s u, ?_, (etaBalancedPlaneSpace negative)ᗮ.smul_mem s hD, ?_⟩
  · change ‖s • u.val‖ = 1
    rw [norm_smul, hs, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · intro v
    have hw : weakForm (etaField η) v (scaleForm s u) = s * weakForm (etaField η) v u := by
      rw [weakForm_eta_sum, weakForm_eta_sum]
      simp only [scaleForm, map_smul, inner_smul_right]
      ring
    rw [hw, he]
    change _ = (E : ℂ) * inner ℂ v.val (s • u.val)
    rw [inner_smul_right]
    ring

private theorem etaBalancedMove_eq_add_ray (negative : Bool) (b h : ℝ) :
    etaBalancedMove negative (etaBalancedPhase negative b) h = etaBalancedPhase negative (b+h) := by
  ext j
  fin_cases j <;> cases negative <;> simp [etaBalancedMove, etaBalancedPhase]
  all_goals ring

/-- Stationarity follows from compactness and the exact linear displacement
term, even if no analytic eigenbasis has been chosen at a crossing. -/
theorem etaBalanced_stationary_complement_of_flat {η E : ℝ} (hη : |η| < 1)
    (hflat : Flat (etaField η) E) (negative : Bool) (b : ℝ) :
    ∃ u : FormVector (etaBalancedPhase negative b), ‖u.val‖ = 1 ∧
      u.val ∈ (etaBalancedPlaneSpace negative)ᗮ ∧
      (∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val) ∧
      inner ℂ u.val (etaBalancedVelocity η negative u) = 0 := by
  have hE := present_nonneg (etaFloor_pos hη).le (etaField_bounded η)
    (etaField_elliptic η) (hflat 0)
  apply etaBalanced_stationary_of_persistent_energy η hη negative _ hE
    (etaBalancedPlaneSpace negative)ᗮ (etaBalancedPlaneSpace negative).isClosed_orthogonal
  intro t
  rw [etaBalancedMove_eq_add_ray]
  exact exists_normalized_complement_state
    (etaBalancedComplementPresent_of_flat hη hflat negative (b+t))

end PeriodicAcoustic.Remark158
