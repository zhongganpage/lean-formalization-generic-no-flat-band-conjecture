import PeriodicAcoustic.Class38DegreeTwoBudget

/-! Bounds for the axial derivative that depend only on the profile cap
and its axial Fourier degree. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class38

open Class36 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The first axial Fourier moment of a profile with a common cap on
every coefficient, multiplied by the fundamental frequency. -/
def finiteDegreeAxialMomentumBudget (M : ℕ) (A : ℝ) : ℝ :=
  (2*Real.pi)*∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1+(j.natAbs : ℝ))*A

theorem finiteDegreeAxialMomentumBudget_nonneg (M : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ finiteDegreeAxialMomentumBudget M A := by
  unfold finiteDegreeAxialMomentumBudget
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

theorem axialScalarMomentum_norm_le_of_finiteDegree (α : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) {A : ℝ} (hA : 0 ≤ A)
    (hcap : ∀ x, |α x| ≤ A) {M : ℕ} (hdegree : AxialProfileDegree M α) :
    ∀ x, ‖scalarMomentum 0 (fun y => (α y : ℂ)) x‖ ≤ finiteDegreeAxialMomentumBudget M A := by
  let S := Finset.Icc (-(M : ℤ)) (M : ℤ)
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
    · have hgt : (M : ℤ) < |j| := by
        by_contra! hj'
        exact hj (Finset.mem_Icc.mpr (abs_le.mp hj'))
      rw [show w j = 0 by simp [w,hj],axialSliceFourierCoeff_eq_zero_of_degree hα hdegree y hgt,norm_zero]
  have hsum : (∑' j : ℤ, (1+(j.natAbs : ℝ))*w j) = ∑ j ∈ S, (1+(j.natAbs : ℝ))*A := by
    rw [tsum_eq_sum (s := S) hout]
    exact Finset.sum_congr rfl fun j hj => by rw [show w j = A by simp [w,hj]]
  have h := (pointwise_budgets_of_axialSlice_firstMoment α hs w hw
    (summable_of_ne_finset_zero (s := S) hout) hcoef).2
  rw [hsum] at h
  exact h

end PeriodicAcoustic.Class38
