import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import PeriodicAcoustic.SchurKernel

/-! A two-sided residual certificate for the Schur complement of a bounded
block operator. The exterior block may be non-self-adjoint. -/

noncomputable section

namespace PeriodicAcoustic.Schur

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Continuous version of the effective low operator. -/
def effective (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y) :
    X →L[ℂ] X :=
  A - B.comp (D.symm.toContinuousLinearMap.comp C)

/-- Continuous realization of the block operator. -/
def continuousBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y) :
    X × Y →L[ℂ] X × Y :=
  (A.coprod B).prod (C.coprod D.toContinuousLinearMap)

@[simp] theorem continuousBlock_apply (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : Y ≃L[ℂ] Y) (v : X × Y) :
    continuousBlock A B C D v = (A v.1 + B v.2, C v.1 + D v.2) := rfl

/-- The residual of the approximate right exterior solution. -/
def rightResidual (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y) (XR : X →L[ℂ] Y) : X →L[ℂ] Y :=
  C - D.toContinuousLinearMap.comp XR

/-- The residual of the approximate left exterior solution. -/
def leftResidual (B : Y →L[ℂ] X) (D : Y ≃L[ℂ] Y) (XL : Y →L[ℂ] X) : Y →L[ℂ] X :=
  B - XL.comp D.toContinuousLinearMap

/-- Effective operator computed with both trial exterior solutions. -/
def trialEffective (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : Y ≃L[ℂ] Y) (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) : X →L[ℂ] X :=
  A - B.comp XR - XL.comp C + XL.comp (D.toContinuousLinearMap.comp XR)

/-- The exact error is the composition of the two residuals with the
exterior inverse between them. -/
theorem effective_eq_trial_sub_residual (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : Y ≃L[ℂ] Y) (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) :
    effective A B C D = trialEffective A B C D XR XL -
      (leftResidual B D XL).comp (D.symm.toContinuousLinearMap.comp (rightResidual C D XR)) := by
  ext v
  simp only [effective, trialEffective, rightResidual, leftResidual, sub_apply,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    map_sub, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  abel

/-- The product bound holds in any compatible pair of low and exterior norms. -/
theorem norm_trial_sub_effective_le (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : Y ≃L[ℂ] Y) (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) :
    ‖trialEffective A B C D XR XL - effective A B C D‖ ≤
      ‖leftResidual B D XL‖ * ‖D.symm.toContinuousLinearMap‖ * ‖rightResidual C D XR‖ := by
  rw [effective_eq_trial_sub_residual A B C D XR XL, sub_sub_cancel]
  calc
    _ ≤ ‖leftResidual B D XL‖ *
        ‖D.symm.toContinuousLinearMap.comp (rightResidual C D XR)‖ :=
      (leftResidual B D XL).opNorm_comp_le _
    _ ≤ ‖leftResidual B D XL‖ *
        (‖D.symm.toContinuousLinearMap‖ * ‖rightResidual C D XR‖) :=
      mul_le_mul_of_nonneg_left (D.symm.toContinuousLinearMap.opNorm_comp_le _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Subtract the residual product from a lower bound on the trial operator. -/
theorem effective_bounded_below (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : Y ≃L[ℂ] Y) (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) {m : ℝ}
    (htrial : ∀ v, m * ‖v‖ ≤ ‖trialEffective A B C D XR XL v‖) (v : X) :
    (m - ‖leftResidual B D XL‖ * ‖D.symm.toContinuousLinearMap‖ * ‖rightResidual C D XR‖) * ‖v‖ ≤
      ‖effective A B C D v‖ := by
  have herror :=
    mul_le_mul_of_nonneg_right (norm_trial_sub_effective_le A B C D XR XL) (norm_nonneg v)
  have hpoint := (trialEffective A B C D XR XL - effective A B C D).le_opNorm v
  rw [sub_apply] at hpoint
  have hcompare := (norm_sub_norm_le (trialEffective A B C D XR XL v)
    (effective A B C D v)).trans (hpoint.trans herror)
  rw [sub_mul]
  linarith [htrial v]

/-- The strict residual test makes the effective map injective. -/
theorem effective_injective_of_residual (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : Y ≃L[ℂ] Y) (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) {m : ℝ}
    (htrial : ∀ v, m * ‖v‖ ≤ ‖trialEffective A B C D XR XL v‖)
    (hstrict : ‖leftResidual B D XL‖ * ‖D.symm.toContinuousLinearMap‖ * ‖rightResidual C D XR‖ < m) :
    Function.Injective (effective A B C D) := by
  change Function.Injective (effective A B C D).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hnorm := effective_bounded_below A B C D XR XL htrial x
  change effective A B C D x = 0 at hx
  rw [hx, norm_zero] at hnorm
  by_contra h
  exact (not_lt_of_ge hnorm) (mul_pos (sub_pos.mpr hstrict) (norm_pos_iff.mpr h))

/-- A strict residual certificate excludes every nonzero solution of the
coupled system. This conclusion needs no finite-dimensional hypothesis. -/
theorem no_nonzero_block_solution_of_residual (A : X →L[ℂ] X) (B : Y →L[ℂ] X)
    (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y) (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) {m : ℝ}
    (htrial : ∀ v, m * ‖v‖ ≤ ‖trialEffective A B C D XR XL v‖)
    (hstrict : ‖leftResidual B D XL‖ * ‖D.symm.toContinuousLinearMap‖ * ‖rightResidual C D XR‖ < m) :
    ¬ ∃ v : X × Y, v ≠ 0 ∧ (A v.1 + B v.2, C v.1 + D v.2) = 0 := by
  rintro ⟨⟨x, y⟩, hnonzero, hsystem⟩
  have hker := (mem_kernel_iff A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv x y).mp
    (show (x, y) ∈ (block A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv).ker from hsystem)
  have hx : effective A B C D x = 0 := hker.1
  have hinj := effective_injective_of_residual A B C D XR XL htrial hstrict
  have hx0 : x = 0 := hinj (hx.trans (map_zero _).symm)
  apply hnonzero
  apply Prod.ext hx0
  change y = 0
  simpa [hx0] using hker.2

/-- In a finite low space the same certificate gives an invertible Schur
complement. -/
theorem isUnit_effective_of_residual [FiniteDimensional ℂ X] (A : X →L[ℂ] X)
    (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y) (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X)
    {m : ℝ} (htrial : ∀ v, m * ‖v‖ ≤ ‖trialEffective A B C D XR XL v‖)
    (hstrict : ‖leftResidual B D XL‖ * ‖D.symm.toContinuousLinearMap‖ * ‖rightResidual C D XR‖ < m) :
    IsUnit (effective A B C D) := by
  let := FiniteDimensional.complete ℂ X
  have hinj : Function.Injective (effective A B C D).toLinearMap :=
    effective_injective_of_residual A B C D XR XL htrial hstrict
  exact ⟨(ContinuousLinearEquiv.ofBijective (effective A B C D) (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))).toUnit, rfl⟩

/-- The residual test gives an invertible full block operator when the
low space is finite-dimensional and the exterior space is complete. -/
theorem isUnit_continuousBlock_of_residual [FiniteDimensional ℂ X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y)
    (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) {m : ℝ}
    (htrial : ∀ v, m * ‖v‖ ≤ ‖trialEffective A B C D XR XL v‖)
    (hstrict : ‖leftResidual B D XL‖ * ‖D.symm.toContinuousLinearMap‖ * ‖rightResidual C D XR‖ < m) :
    IsUnit (continuousBlock A B C D) := by
  let := FiniteDimensional.complete ℂ X
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · change Function.Injective (continuousBlock A B C D).toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    exact no_nonzero_block_solution_of_residual A B C D XR XL htrial hstrict ⟨v, hv0, hv⟩
  · intro v
    have hsurj := (ContinuousLinearMap.isUnit_iff_bijective.mp
      (isUnit_effective_of_residual A B C D XR XL htrial hstrict)).2
    obtain ⟨x, hx⟩ := hsurj (v.1 - B (D.symm v.2))
    refine ⟨(x, D.symm (v.2 - C x)), ?_⟩
    simp only [effective, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      at hx
    apply Prod.ext
    · simp only [continuousBlock_apply, map_sub]
      rw [← add_sub_assoc, ← sub_add_eq_add_sub, hx, sub_add_cancel]
    · simp only [continuousBlock_apply, ContinuousLinearEquiv.apply_symm_apply]
      abel

end PeriodicAcoustic.Schur
