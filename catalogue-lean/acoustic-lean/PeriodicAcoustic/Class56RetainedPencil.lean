import PeriodicAcoustic.Class56ExplicitBridge
import PeriodicAcoustic.Class39ResidualAbsorption

/-! The Class 56 retained weak pencil is the literal complex pencil
with a bounded value-space correction. The existing complex Fredholm
criterion promotes signed injectivity to a bounded graph inverse. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class56

attribute [local instance] circleHaarMeasureSpace

/-- The reference after removing a bounded normalized value-space term. -/
def retainedPencil (e : ℝ) (β : Fin 2 → ℝ) (W : CellL2 →L[ℂ] CellL2) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  normalizedPencil e β-(formGraphValue 0).adjoint.comp (W.comp (formGraphValue 0))

theorem retainedPencil_eq_scaled_potential (e : ℝ) (β : Fin 2 → ℝ)
    (W : CellL2 →L[ℂ] CellL2) :
    retainedPencil e β W =
      ((physicalScale:ℂ)⁻¹) • complexPencilWithPotential Class49.tensor.field
        Class49.tensor.boundedField (physicalScale*e) (-((physicalScale:ℂ) • W)) (comparisonPhase β) := by
  have hscale : (physicalScale:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr physicalScale_pos.ne'
  apply ContinuousLinearMap.ext
  intro u
  let V := formGraphValue 0
  let T := complexFormPencil Class49.tensor.field Class49.tensor.boundedField
    (physicalScale*e) (comparisonPhase β)
  change (physicalScale:ℂ)⁻¹ • T u-V.adjoint (W (V u)) =
    (physicalScale:ℂ)⁻¹ •
      (T u + V.adjoint ((-((physicalScale:ℂ) • W)) (V u)))
  simp only [neg_apply,smul_apply,map_neg,map_smul,smul_add,smul_neg,smul_smul,
    inv_mul_cancel₀ hscale,one_smul,sub_eq_add_neg]

/-- Signed injectivity of a retained reference gives its bounded inverse
on the same physical form graph. -/
theorem retainedPencil_bijective_of_injective (e : ℝ) (β : Fin 2 → ℝ)
    (W : CellL2 →L[ℂ] CellL2) (hi : Function.Injective (retainedPencil e β W)) :
    Function.Bijective (retainedPencil e β W) := by
  let T := complexPencilWithPotential Class49.tensor.field Class49.tensor.boundedField
    (physicalScale*e) (-((physicalScale:ℂ) • W)) (comparisonPhase β)
  have hscale : (physicalScale:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr physicalScale_pos.ne'
  have hT : Function.Injective T := by
    intro u v huv
    apply hi
    rw [retainedPencil_eq_scaled_potential]
    change (physicalScale:ℂ)⁻¹ • T u = (physicalScale:ℂ)⁻¹ • T v
    rw [huv]
  have hUnit : IsUnit T :=
    Class39.isUnit_complexPencilWithPotential_of_injective
      _ _ (by norm_num : (0:ℝ) < 1/50) Class49.elliptic _ _ _ hT
  refine ⟨hi,fun f => ?_⟩
  obtain ⟨u,hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hUnit).surjective
    ((physicalScale:ℂ) • f)
  refine ⟨u,?_⟩
  rw [retainedPencil_eq_scaled_potential]
  change (physicalScale:ℂ)⁻¹ • T u = f
  rw [hu,smul_smul,inv_mul_cancel₀ hscale,one_smul]

/-- The invertible retained weak reference. -/
def retainedPencilEquiv (e : ℝ) (β : Fin 2 → ℝ) (W : CellL2 →L[ℂ] CellL2)
    (hi : Function.Injective (retainedPencil e β W)) : formGraph 0 ≃L[ℂ] formGraph 0 :=
  ContinuousLinearEquiv.ofBijective (retainedPencil e β W)
    (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (retainedPencil_bijective_of_injective e β W hi).surjective)

theorem retainedPencilEquiv_toContinuousLinearMap (e : ℝ) (β : Fin 2 → ℝ)
    (W : CellL2 →L[ℂ] CellL2) (hi : Function.Injective (retainedPencil e β W)) :
    (retainedPencilEquiv e β W hi).toContinuousLinearMap = retainedPencil e β W := rfl

end PeriodicAcoustic.Class56
