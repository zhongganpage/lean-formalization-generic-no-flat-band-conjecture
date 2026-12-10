import PeriodicAcoustic.BalancedPhaseMove
import PeriodicAcoustic.StationaryOverlap
import PeriodicAcoustic.EtaBalancedRayReduction

/-! The actual spectral projector bound for a balanced displacement of a stationary source. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark158

open Inertia.R159 Class43
open private etaFloor etaFloor_pos from PeriodicAcoustic.EtaBalancedRayReduction
open private shiftVector shiftVector_val from PeriodicAcoustic.BalancedPhaseMove
/-- The spectral mass bound with a prescribed upper estimate on the velocity variance. -/
theorem etaBalancedMove_projection_le_of_variance (η : ℝ) (hη : |η| < 1)
    (negative : Bool) {k : Phase} (h E lo hi variance : ℝ) (hgap : hi < E + 2*h^2)
    (u : FormVector k) (hu : ‖u.val‖ = 1)
    (he : ∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val)
    (hstationary : (inner ℂ u.val (etaBalancedVelocity η negative u)).re = 0)
    (hvariance : h^2 * ‖etaBalancedVelocity η negative u‖ ^ 2 ≤ variance) :
    ‖realFibreSpectralShellProjection (etaField η) (etaField_bounded η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η)
      (etaBalancedMove negative k h) lo hi u.val‖^2 ≤
        variance / (variance + (E + 2*h^2 - hi)^2) := by
  let μ := E + 2*h^2
  let v : FormVector (etaBalancedMove negative k h) := shiftVector u
  let y := (μ : ℂ) • u.val + (h : ℂ) • etaBalancedVelocity η negative u
  have hv : v.val = u.val := shiftVector_val u
  have hy : ∀ w : FormVector (etaBalancedMove negative k h),
      weakForm (etaField η) w v = inner ℂ w.val y := etaBalancedMove_eigen_residual η negative h E u he
  have hn : (inner ℂ u.val u.val).re = 1 := by
    have heq : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
    rw [heq, hu, one_pow]
  have hm : (inner ℂ v.val y).re = μ := by
    have hs (s : ℂ) (f : CellL2) : inner ℂ u.val (s • f) = s * inner ℂ u.val f := inner_smul_right _ _ _
    rw [hv, show y = (μ : ℂ) • u.val + (h : ℂ) • etaBalancedVelocity η negative u from rfl,
      inner_add_right, hs, hs, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      hn, hstationary, mul_one, mul_zero, add_zero]
  have hr : ‖y - (μ : ℂ) • v.val‖ ^ 2 ≤ variance := by
    rw [hv, show y - (μ : ℂ) • u.val = (h : ℂ) • etaBalancedVelocity η negative u from by dsimp [y]; abel,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact hvariance
  have h' := fibreShell_projection_mass_le_of_centered_residual (etaField η) (etaField_bounded η)
    (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η)
    _ lo hi μ variance hgap v (hv.symm ▸ hu) y hy hm hr
  rwa [hv] at h'


end PeriodicAcoustic.Remark158
