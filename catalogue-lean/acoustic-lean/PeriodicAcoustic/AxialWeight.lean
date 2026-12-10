import PeriodicAcoustic.AxialProductInvariance

/-! The axial scalar multiplier has a real quadratic form given by its
weighted mass, even when the weight is merely measurable. -/

noncomputable section
open MeasureTheory UnitAddTorus
open scoped InnerProductSpace
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

def axialWeightedMass (A : Field) (v : CellL2) : ℝ :=
  ∫ x, A x 0 0 * ‖v x‖^2

theorem inner_axialEntry (A : Field) (hA : BoundedField A) (v : CellL2) :
    inner ℂ v (fieldEntryCLM A hA 0 0 v) = (axialWeightedMass A v : ℂ) := by
  rw [L2.inner_def, axialWeightedMass, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae A hA 0 0 v] with x hx
  rw [hx]
  change inner ℂ (v x) ((A x 0 0 : ℂ) • v x) = _
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem axialWeightedMass_ge (A : Field) (hA : BoundedField A) (b : ℝ)
    (hb : ∀ᵐ x : Cell, b ≤ A x 0 0) (v : CellL2) : b*‖v‖^2 ≤ axialWeightedMass A v := by
  let T := fieldEntryCLM A hA 0 0
  have hh := congrArg Complex.re (inner_axialEntry A hA v)
  rw [Complex.ofReal_re] at hh
  rw [← hh,AxialResistance.norm_sq_physical, ← integral_const_mul,L2.inner_def]
  change _ ≤ RCLike.re (∫ x, inner ℂ (v x) (T v x))
  rw [← integral_re (L2.integrable_inner v (T v))]
  apply integral_mono_ae (((Lp.memLp v).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul b)
    (L2.integrable_inner v (T v)).re
  filter_upwards [fieldEntryCLM_ae A hA 0 0 v,hb] with x hx hbx
  change _ ≤ (inner ℂ (v x) (fieldEntryCLM A hA 0 0 v x)).re
  rw [hx]
  change _ ≤ (inner ℂ (v x) ((A x 0 0 : ℂ) • v x)).re
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  simpa [Complex.mul_re,← Complex.ofReal_pow] using mul_le_mul_of_nonneg_right hbx (sq_nonneg ‖v x‖)

end PeriodicAcoustic
