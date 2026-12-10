import PeriodicAcoustic.R068CanonicalPoisson
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Instances.AddCircle.Real

/-! Connectedness of the full unit cotangent shell in the torus trivialization. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Remark068

/-- Normalizing the momentum radially identifies the unit shell with the
continuous image of the torus times the circle of directions. -/
theorem isConnected_torus_unit_cotangent_shell
    (q : UnitAddTorus (Fin 2) → LocalPlane → ℝ)
    (hCont : Continuous (fun p : UnitAddTorus (Fin 2) × LocalPlane => q p.1 p.2))
    (hPos : ∀ x v, v ≠ 0 → 0 < q x v) (hZero : ∀ x, q x 0 = 0)
    (hHom : ∀ x (a : ℝ) v, q x (a • v) = a ^ 2 * q x v) :
    IsConnected {p : UnitAddTorus (Fin 2) × LocalPlane | q p.1 p.2 = 1} := by
  let D := (univ : Set (UnitAddTorus (Fin 2))) ×ˢ Metric.sphere (0 : LocalPlane) 1
  let normal (p : UnitAddTorus (Fin 2) × LocalPlane) :=
    (p.1, (Real.sqrt (q p.1 p.2))⁻¹ • p.2)
  have hRank : 1 < Module.rank ℝ LocalPlane := by
    change 1 < Module.rank ℝ (ℝ × ℝ)
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have hConnected : IsConnected D := isConnected_univ.prod (isConnected_sphere hRank 0 zero_le_one)
  have hMomentum (p : UnitAddTorus (Fin 2) × LocalPlane) (hp : p ∈ D) : p.2 ≠ 0 := by
    have hn : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.2
    intro hz
    simp [hz] at hn
  have hNormal : ContinuousOn normal D := by
    intro p hp
    have hRoot : ContinuousAt (fun z => Real.sqrt (q z.1 z.2)) p :=
      Real.continuous_sqrt.continuousAt.comp hCont.continuousAt
    exact (continuous_fst.continuousAt.prodMk
      ((hRoot.inv₀ (Real.sqrt_pos.mpr (hPos p.1 p.2 (hMomentum p hp))).ne').smul
        continuous_snd.continuousAt)).continuousWithinAt
  suffices hImage : normal '' D = {p | q p.1 p.2 = 1} by
    rw [← hImage]
    exact hConnected.image normal hNormal
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    change q z.1 ((Real.sqrt (q z.1 z.2))⁻¹ • z.2) = 1
    have hq := hPos z.1 z.2 (hMomentum z hz)
    rw [hHom, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
  · intro hp
    change q p.1 p.2 = 1 at hp
    have hv : p.2 ≠ 0 := by
      intro hz
      rw [hz, hZero] at hp
      exact zero_ne_one hp
    have hn := norm_pos_iff.mpr hv
    let z := (p.1, ‖p.2‖⁻¹ • p.2)
    refine ⟨z, ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      change ‖‖p.2‖⁻¹ • p.2‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    · change (p.1, (Real.sqrt (q p.1 (‖p.2‖⁻¹ • p.2)))⁻¹ • (‖p.2‖⁻¹ • p.2)) = p
      rw [hHom, hp, mul_one, Real.sqrt_sq (inv_nonneg.mpr hn.le), inv_inv,
        smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- The constant radius on the unit shell gives the homogeneous polynomial
identity for arbitrary momentum, including the zero section. -/
theorem rotating_quadratic_radius_of_unit_shell {X : Type*}
    (q₀ q₁ q₂ : X → LocalPlane → ℝ)
    (hPos : ∀ x v, v ≠ 0 → 0 < q₀ x v)
    (hZero₀ : ∀ x, q₀ x 0 = 0) (hZero₁ : ∀ x, q₁ x 0 = 0) (hZero₂ : ∀ x, q₂ x 0 = 0)
    (hHom₀ : ∀ x (a : ℝ) v, q₀ x (a • v) = a ^ 2 * q₀ x v)
    (hHom₁ : ∀ x (a : ℝ) v, q₁ x (a • v) = a ^ 2 * q₁ x v)
    (hHom₂ : ∀ x (a : ℝ) v, q₂ x (a • v) = a ^ 2 * q₂ x v)
    (c : ℝ) (hRadius : ∀ x v, q₀ x v = 1 → q₁ x v ^ 2 + q₂ x v ^ 2 = c ^ 2) :
    ∀ x v, q₁ x v ^ 2 + q₂ x v ^ 2 = c ^ 2 * q₀ x v ^ 2 := by
  intro x v
  by_cases hv : v = 0
  · simp [hv, hZero₀, hZero₁, hZero₂]
  let a := (Real.sqrt (q₀ x v))⁻¹
  have hq := hPos x v hv
  have ha : a ^ 2 = (q₀ x v)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hq.le]
  have hu : q₀ x (a • v) = 1 := by
    rw [hHom₀, ha, inv_mul_cancel₀ hq.ne']
  have h := hRadius x (a • v) hu
  rw [hHom₁, hHom₂, ha] at h
  field_simp [hq.ne'] at h
  linear_combination h

end PeriodicAcoustic.Remark068
