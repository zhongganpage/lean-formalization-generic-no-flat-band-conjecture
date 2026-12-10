import PeriodicAcoustic.Class201ExactConcreteSpectrum

/-! The literal increment meets the hypotheses of the mixed comparison
theorems, and its physical spectrum uses the ordinary resolvent test. -/

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open private class201ActiveMatrix_symm from PeriodicAcoustic.Class201ActiveModeProjection
open private passivePotential_nonneg from PeriodicAcoustic.Class201NegativeBlocks

/-- The three-dimensional normalized kinetic part is a nonnegative bounded field. -/
theorem class201ActiveTensor_nonnegative : RealElliptic class201ActiveTensor.field 0 := by
  intro x v
  simp only [class201ActiveTensor,constantTensor_field,zero_mul]
  norm_num [class201ActiveMatrix,Fin.sum_univ_three,Matrix.diagonal_apply,← pow_two]
  change 0 ≤ (Real.pi^2)⁻¹*(1/4)*v 0^2 + 2/(4*Real.pi^2)*v 1^2 + 0*v 2^2
  positivity

/-- The literal cosine is nonnegative as a quadratic form on the mass space. -/
theorem class201LiteralPassivePotentialOperator_nonnegative {c : ℝ} (hc : 0 < c) :
    ComplexCoercive (class201LiteralPassivePotentialOperator c) 0 := by
  intro u
  let V := class201LiteralPassivePotentialOperator c
  change 0 * ‖u‖^2 ≤ RCLike.re (inner ℂ u (V u))
  rw [zero_mul,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  apply integral_nonneg_of_ae
  filter_upwards [potentialOperator_ae (class201PassivePotential c)
    (continuous_boundedPotential (class201PassivePotential_continuous c)) u] with x hx
  change (V u) x = _ at hx
  rw [hx,← smul_eq_mul,inner_smul_right]
  change 0 ≤ ((class201PassivePotential c x : ℂ) * inner ℂ (u x) (u x)).re
  rw [Complex.re_ofReal_mul]
  change 0 ≤ class201PassivePotential c x * RCLike.re (inner ℂ (u x) (u x))
  exact mul_nonneg (passivePotential_nonneg c hc x) (inner_self_nonneg (𝕜 := ℂ))

/-- Away from the negative reference energy, the physical test is the
ordinary real spectrum of the negative resolvent at the reciprocal energy. -/
theorem class201PhysicalIncrementSpectrum_mem_iff_resolventSpectrum
    (c a b β μ : ℝ) (hμ : μ+β ≠ 0)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β) :
    μ ∈ class201PhysicalIncrementSpectrum c a b β R ↔ (μ+β)⁻¹ ∈ spectrum ℝ R.physical := by
  change (¬ IsUnit (1 - ((μ+β : ℝ) : ℂ) • R.physical)) ↔ _
  rw [spectrum.mem_iff]
  apply not_congr
  let A := CellL2 →L[ℂ] CellL2
  have hA : IsUnit (algebraMap ℝ A (μ+β)) := (isUnit_iff_ne_zero.mpr hμ).map _
  have he : algebraMap ℝ A (μ+β) * (algebraMap ℝ A (μ+β)⁻¹ - R.physical) =
        1 - ((μ+β : ℝ) : ℂ) • R.physical := by
    rw [mul_sub,← map_mul,mul_inv_cancel₀ hμ,map_one,← Algebra.smul_def]
    rfl
  exact he ▸ hA.mul_left_iff

end PeriodicAcoustic
