import PeriodicAcoustic.Class43AxialSector

/-! The exact linked physical pencil, through its quadratic axial term. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class47

open Class43
attribute [local instance] circleHaarMeasureSpace

/-- The full form-graph realization of the quadratic axial coefficient. -/
def axialProfileQuadratic (α : Cell → ℝ) (hα : Continuous α) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  (formGraphValue 0).adjoint.comp ((axialProfileMultiplier α hα).comp (formGraphValue 0))

private theorem inner_axialProfileQuadratic_modes (α : Cell → ℝ) (hα : Continuous α)
    (m n : Index) :
    inner ℂ (fourierGraphMode m) (axialProfileQuadratic α hα (fourierGraphMode n)) =
      axialProfileCoeff α (m-n) := by
  simp only [axialProfileQuadratic,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,fourierGraphMode_value]
  exact inner_axialProfileMultiplier_modes α hα m n

private theorem inner_axialProfileDerivative_modes (α : Cell → ℝ) (hα : Continuous α)
    (m n : Index) :
    inner ℂ (fourierGraphMode m) (axialProfileDerivative α hα (fourierGraphMode n)) =
      (((axialMomentum m+axialMomentum n : ℝ) : ℂ)*axialProfileCoeff α (m-n)) := by
  have hg (r : Index) : formGraphGrad 0 0 (fourierGraphMode r) =
      (axialMomentum r : ℂ) • mFourierBasis r := by
    change (modeVector 0 r).grad 0 = _
    simp [modeVector,momentum,axialMomentum]
  simp only [axialProfileDerivative,add_apply,inner_add_right,ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  simp only [fourierGraphMode_value,hg,inner_smul_left,map_smul,inner_smul_right,Complex.conj_ofReal,
    inner_axialProfileMultiplier_modes,Complex.ofReal_add]
  ring

private theorem graphOperator_eq_of_modePairs
    (T U : formGraph 0 →L[ℂ] formGraph 0)
    (h : ∀ m n : Index, inner ℂ (fourierGraphMode m) (T (fourierGraphMode n)) =
      inner ℂ (fourierGraphMode m) (U (fourierGraphMode n))) : T = U := by
  let R := T-U
  have hm (n : Index) : R (fourierGraphMode n) = 0 := by
    apply eq_zero_of_fourierGraphMode_tests
    intro m
    simp only [R,sub_apply,inner_sub_right,h,sub_self]
  have hR : R = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    have hv : R.adjoint v = 0 := by
      apply eq_zero_of_fourierGraphMode_tests
      intro n
      rw [R.adjoint_inner_right,hm,inner_zero_left]
    rw [← R.adjoint_inner_left,hv,inner_zero_left]
    simp
  exact sub_eq_zero.mp hR

/-- The original linked physical pencil is exactly quadratic on the
whole graph. Its linear and quadratic coefficients are the stationary
first-order axial expression and multiplication by the same profile. -/
theorem stationaryFormPencil_linked_quadratic
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c : Fin 2 → ℝ) (hα : Continuous α)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hA : BoundedField (stationaryField α G c)) (E s : ℝ) :
    formPencil (stationaryField α G c) hA E (linkedPhase b c s) =
      formPencil (stationaryField α G c) hA E (linkedPhase b c 0) +
        s • axialProfileDerivative α hα + s^2 • axialProfileQuadratic α hα := by
  apply graphOperator_eq_of_modePairs
  intro m n
  have hReal (t : ℝ) (w : formGraph 0) :
      inner ℂ (fourierGraphMode m) (t • w) =
        (t : ℂ)*inner ℂ (fourierGraphMode m) w := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right]
    rfl
  simp only [add_apply,smul_apply,inner_add_right,hReal]
  rw [inner_axialProfileDerivative_modes,inner_axialProfileQuadratic_modes,
    inner_formPencil_physical,inner_formPencil_physical,
    fourierGraphMode_shift,fourierGraphMode_shift,fourierGraphMode_shift,fourierGraphMode_shift,
    stationaryField_weakForm_linked_modes α G b c hα hG,
    stationaryField_weakForm_linked_modes α G b c hα hG]
  simp only [add_zero,Complex.ofReal_add,Complex.ofReal_pow]
  ring

end PeriodicAcoustic.Class47
