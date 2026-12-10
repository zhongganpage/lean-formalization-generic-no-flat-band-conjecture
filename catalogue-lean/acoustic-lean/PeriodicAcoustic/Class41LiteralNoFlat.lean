import PeriodicAcoustic.Class41LayeredExampleProfiles
import PeriodicAcoustic.Class41LayeredWindingWindow

/-! Literal consequences of a uniform omission radius for the physical
layered winding family. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class37 Class39 Class43

/-- The circle form of the literal axial reference. -/
def layeredExampleReferenceAxialCircle (t : UnitAddCircle) : ℝ :=
  3 + (fourier 2 t).re

theorem layeredExampleReferenceAxialCircle_lift (t : ℝ) :
    layeredExampleReferenceAxialCircle (t : UnitAddCircle) = layeredExampleReferenceAxial t := by
  unfold layeredExampleReferenceAxialCircle layeredExampleReferenceAxial
  rw [fourier_coe_apply]
  have he : 2 * ↑Real.pi * Complex.I * ↑(2 : ℤ) * ↑t / ↑(1 : ℝ) =
      ((4 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    norm_num
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]

theorem layeredExampleReferenceAxialCircle_smooth :
    ContDiff ℝ ∞ (fun t : ℝ => layeredExampleReferenceAxialCircle (t : UnitAddCircle)) := by
  simp_rw [layeredExampleReferenceAxialCircle_lift]
  exact layeredExampleReferenceAxial_smooth

theorem layeredExampleReferenceAxialCircle_pos (t : UnitAddCircle) :
    0 < layeredExampleReferenceAxialCircle t := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [layeredExampleReferenceAxialCircle_lift]
  exact layeredExampleReferenceAxial_pos s

theorem layeredExampleReferenceAxialCircle_eq_axialProfile (x : Cell) :
    layeredExampleReferenceAxialCircle (x 0) = axialProfile layeredExampleReferenceAxial x := by
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  rw [axialProfile_lift _ layeredExampleReferenceAxial_periodic]
  exact layeredExampleReferenceAxialCircle_lift (y 0)

theorem layeredExampleAxialProfile_winding_floor (N : ℕ) (x : Cell) :
    (13/6 : ℝ) ≤ layeredExampleReferenceAxialCircle (x 0) * layeredExampleReferenceLayer (x 2) +
      layeredExampleFastProfile (fastCirclePoint x (N • x 1)) := by
  rw [layeredExampleReferenceAxialCircle_eq_axialProfile, ← layeredExampleAxialProfile_eq_winding]
  exact layeredExampleAxialProfile_floor N x

/-- Any uniform radius in the physical winding theorem includes the
literal unperturbed field and a whole interval of fixed period-breaking
amplitudes. The same winding threshold works for every amplitude in it. -/
theorem eventually_layeredExample_noFlatOn_of_windingRadius
    (I : ℕ → Set ℝ)
    (hRadius : ∃ r > 0, ∀ᶠ N : ℕ in atTop, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 r p →
      NoFlatOn (stationaryField (fun x =>
        layeredExampleReferenceAxialCircle (x 0) * layeredExampleReferenceLayer (x 2) +
          layeredExampleFastProfile (fastCirclePoint x (N • x 1)) + p x)
        (layeredTransverseMatrix layeredExampleConductivityX 0 (fun _ => 1)) 0) (I N)) :
    ∃ ε > 0, ε ≤ (7/6 : ℝ) ∧ ∀ᶠ N : ℕ in atTop,
      NoFlatOn (layeredExampleField N) (I N) ∧
      ∀ a ∈ Ioc 0 ε, NoFlatOn (layeredExampleSlowField N a) (I N) ∧
        RealElliptic (layeredExampleSlowField N a) 1 ∧
        ∀ v : Cell, v 0 = 0 →
          (∀ x, layeredExampleSlowField N a (x + v) = layeredExampleSlowField N a x) →
          v = 0 := by
  obtain ⟨r, hr, hOmit⟩ := hRadius
  let ε := min r (7/6 : ℝ)
  have hε : 0 < ε := lt_min hr (by norm_num)
  have hεr : ε ≤ r := min_le_left _ _
  have hεbound : ε ≤ 7/6 := min_le_right _ _
  refine ⟨ε, hε, hεbound, ?_⟩
  filter_upwards [hOmit] with N hN
  have hSlow (a : ℝ) (ha : |a| ≤ r) : NoFlatOn (layeredExampleSlowField N a) (I N) := by
    have hBudget : AxialDerivativesBounded 4 r (layeredExampleSlowPerturbation a) :=
      fun k hk x => (layeredExampleSlowPerturbation_axialBudget a 4 k hk x).trans ha
    have h := hN _ (layeredExampleSlowPerturbation_smooth a) hBudget
    rw [layeredExampleSlowField_eq_stationaryField]
    simpa only [layeredExampleReferenceAxialCircle_eq_axialProfile] using h
  have hBase : layeredExampleSlowField N 0 = layeredExampleField N := by
    funext x i j
    simp [layeredExampleSlowField, layeredExampleSlowPerturbation, layeredExampleField]
  refine ⟨hBase ▸ hSlow 0 (abs_zero.trans_le hr.le), fun a ha => ?_⟩
  have hAbs : |a| = a := abs_of_pos ha.1
  exact ⟨hSlow a (by rw [hAbs]; exact ha.2.trans hεr),
    layeredExampleSlowField_elliptic N (by rw [hAbs]; exact ha.2.trans hεbound),
    layeredExampleSlowField_no_short_transverse_period N ha.1⟩

/-- The literal finite-Fourier field and its period-breaking perturbations
have no flat energies up to a positive multiple of the squared winding
degree. Both the multiple and the amplitude radius are fixed before the
winding threshold is chosen. -/
theorem eventually_layeredExample_noFlatOn_lowEnergy :
    ∃ κ > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ (7/6 : ℝ) ∧ ∀ᶠ N : ℕ in atTop,
      NoFlatOn (layeredExampleField N) (Iic (κ * (N : ℝ)^2)) ∧
      ∀ a ∈ Ioc 0 ε, NoFlatOn (layeredExampleSlowField N a) (Iic (κ * (N : ℝ)^2)) ∧
        RealElliptic (layeredExampleSlowField N a) 1 ∧
        ∀ v : Cell, v 0 = 0 →
          (∀ x, layeredExampleSlowField N a (x + v) = layeredExampleSlowField N a x) →
          v = 0 := by
  obtain ⟨κ, hκ, r, hr, hOmit⟩ := eventually_noFlatOn_layered_winding_lowEnergy
    layeredExampleReferenceAxialCircle layeredExampleReferenceLayer layeredExampleConductivityX (fun _ => 1)
    layeredExampleReferenceAxialCircle_smooth layeredExampleReferenceLayer_smooth
    layeredExampleConductivityX_smooth contDiff_const
    layeredExampleReferenceAxialCircle_pos layeredExampleReferenceLayer_pos
    layeredExampleConductivityX_pos (fun _ => zero_lt_one)
    layeredExampleFastProfile layeredExampleFastProfile_smooth layeredExampleFastProfile_fastMean
    (by norm_num : (0 : ℝ) < 13/6) (Eventually.of_forall layeredExampleAxialProfile_winding_floor)
  exact ⟨κ, hκ, eventually_layeredExample_noFlatOn_of_windingRadius
    (fun N => Iic (κ * (N : ℝ)^2)) ⟨r, hr, hOmit⟩⟩

end PeriodicAcoustic.Class41
