import PeriodicAcoustic.Class36FirstMomentBudget
import PeriodicAcoustic.UniformAxialDrift

/-! The constants in the degree-two row and zero-mode estimates
depend only on the profile bounds. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class38

open Class36 Class37 Class43
attribute [local instance] circleHaarMeasureSpace
local instance degreeTwoBudgetCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem axialProfileMultiplier_opNorm_le_cap
    (α : Cell → ℝ) (hα : Continuous α) {A : ℝ} (hA : 0 ≤ A) (hcap : ∀ x, |α x| ≤ A) :
    ‖axialProfileMultiplier α hα‖ ≤ A :=
  fieldEntryCLM_norm_le_of_ae_bound _ _ 0 0 hA (Eventually.of_forall hcap)

theorem norm_axialSliceFourierCoeff_le_cap (α : Cell → ℝ) {A : ℝ}
    (hcap : ∀ x, |α x| ≤ A) (y : TransverseCell) (j : ℤ) :
    ‖axialSliceFourierCoeff α y j‖ ≤ A := by
  unfold axialSliceFourierCoeff fourierCoeff
  have h := norm_integral_le_of_norm_le_const (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (C := A) (f := fun t => fourier (-j) t • (α (axialCirclePoint t y) : ℂ))
    (Eventually.of_forall fun t => by
      rw [norm_smul,show ‖fourier (-j) t‖ = 1 by rw [fourier_apply,Circle.norm_coe],
        one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact hcap _)
  simpa using h

/-- A uniform absolute cap on a degree-two profile controls its axial
momentum, regardless of its transverse Fourier support. -/
theorem axialScalarMomentum_norm_le_of_degree_two (α : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) {A : ℝ} (hA : 0 ≤ A)
    (hcap : ∀ x, |α x| ≤ A) (hdegree : AxialProfileDegree 2 α) :
    ∀ x, ‖scalarMomentum 0 (fun y => (α y : ℂ)) x‖ ≤ 22*Real.pi*A := by
  let S := Finset.Icc (-2 : ℤ) 2
  let w (j : ℤ) := if j ∈ S then A else 0
  have hα : Continuous α := Complex.continuous_re.comp hs.continuous
  have hw (j : ℤ) : 0 ≤ w j := by
    dsimp only [w]
    split_ifs
    · exact hA
    · exact le_rfl
  have hout (j : ℤ) (hj : j ∉ S) : (1+(j.natAbs : ℝ))*w j = 0 := by simp [w,hj]
  have hcoef (y : TransverseCell) (j : ℤ) : ‖axialSliceFourierCoeff α y j‖ ≤ w j := by
    by_cases hj : j ∈ S
    · simpa only [w,ite_eq_left hj] using norm_axialSliceFourierCoeff_le_cap α hcap y j
    · have hgt : (2 : ℤ) < |j| := by
        by_contra! hj'
        exact hj (Finset.mem_Icc.mpr (abs_le.mp hj'))
      rw [show w j = 0 by simp [w,hj],axialSliceFourierCoeff_eq_zero_of_degree hα hdegree y hgt,norm_zero]
  have hsum : (∑' j : ℤ, (1+(j.natAbs : ℝ))*w j) = 11*A := by
    rw [tsum_eq_sum (s := S) hout]
    have hS : S = {-2,-1,0,1,2} := by decide
    rw [hS]
    norm_num [w,hS,Finset.sum_insert]
    ring
  have h := (pointwise_budgets_of_axialSlice_firstMoment α hs w hw
    (summable_of_ne_finset_zero (s := S) hout) hcoef).2
  rw [hsum] at h
  intro x
  convert h x using 1
  ring

end PeriodicAcoustic.Class38
