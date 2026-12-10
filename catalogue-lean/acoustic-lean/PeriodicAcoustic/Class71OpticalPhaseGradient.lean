import PeriodicAcoustic.Class71OpticalAxialPullback

/-! The full covariant gradient under the optical chart obeys the
ordinary derivative matrix rule together with the half-density term. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class71

attribute [local instance] circleHaarMeasureSpace

def opticalPhaseGradient (i : Fin 3) (u : formGraph 0) : CellL2 :=
  formGraphGrad 0 i u + (opticalHalfPeriodPhase i : ℂ) • formGraphValue 0 u

theorem opticalPhaseGradient_axial (u : formGraph 0) :
    opticalPhaseGradient 0 u = opticalAxialMomentum u := rfl

theorem opticalPhaseGradient_transverse (i : Fin 2) (u : formGraph 0) :
    opticalPhaseGradient i.succ u = formGraphGrad 0 i.succ u := by
  have h : opticalHalfPeriodPhase i.succ = 0 := by fin_cases i <;> rfl
  simp only [opticalPhaseGradient,h,Complex.ofReal_zero,zero_smul,add_zero]

private theorem opticalPhaseGradient_shift (i : Fin 3) (u : formGraph 0) :
    formGraphGrad opticalHalfPeriodPhase i (formGraphShift 0 opticalHalfPeriodPhase u) =
      opticalPhaseGradient i u := by
  rw [formGraphGrad_shift]
  simp only [Pi.zero_apply,sub_zero,opticalPhaseGradient]

private theorem opticalPhaseGradient_shift_inv (i : Fin 3) (u : formGraph opticalHalfPeriodPhase) :
    opticalPhaseGradient i (formGraphShift opticalHalfPeriodPhase 0 u) =
      formGraphGrad opticalHalfPeriodPhase i u := by
  rw [← opticalPhaseGradient_shift]
  have h : formGraphShift 0 opticalHalfPeriodPhase (formGraphShift opticalHalfPeriodPhase 0 u) = u :=
    (formGraphShift opticalHalfPeriodPhase 0).symm_apply_apply u
  rw [h]

theorem opticalPhaseGradient_mul (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (i : Fin 3) (u : formGraph 0) :
    opticalPhaseGradient i (realProfileGraphMul g hg u) =
      realProfileMul g (opticalPhaseGradient i u) +
      (-Complex.I) • realProfileMul (realProfileDerivative g hg i) (formGraphValue 0 u) := by
  simp only [opticalPhaseGradient,realProfileGraphMul_grad,realProfileGraphMul_value,map_add,map_smul]
  abel

theorem opticalAxialMomentum_mul_from_phase (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (u : formGraph 0) :
    opticalAxialMomentum (realProfileGraphMul g hg u) =
      realProfileMul g (opticalAxialMomentum u) +
      (-Complex.I) • realProfileMul (realProfileDerivative g hg 0) (formGraphValue 0 u) :=
  opticalPhaseGradient_mul g hg 0 u

theorem opticalHalfDensityPullback_phaseGradient_ae {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection)) (i : Fin 3) (u : formGraph 0) :
    ∀ᵐ x ∂(volume : Measure Cell), opticalPhaseGradient i (opticalHalfDensityPullback P g hg u) x =
      P.phase x * ((g x : ℂ) * (∑ j, (D x j i : ℂ)*opticalPhaseGradient j u (F x)) -
        Complex.I*(realProfileDerivative g hg i x : ℂ)*formGraphValue 0 u (F x)) := by
  let w := opticalRawPullback P u
  let m := opticalPhaseGradient i w
  let v := formGraphValue 0 w
  let p := realProfileDerivative g hg i
  have hM : ∀ᵐ x ∂(volume : Measure Cell), m x =
      P.phase x * ∑ j, (D x j i : ℂ)*opticalPhaseGradient j u (F x) := by
    filter_upwards [P.grad_ae (formGraphShift 0 opticalHalfPeriodPhase u) i] with x hx
    change opticalPhaseGradient i (formGraphShift opticalHalfPeriodPhase 0
      (P.map (formGraphShift 0 opticalHalfPeriodPhase u))) x = _
    rw [opticalPhaseGradient_shift_inv,hx]
    simp only [opticalPhaseGradient_shift]
  have hV : ∀ᵐ x ∂(volume : Measure Cell), v x = P.phase x*formGraphValue 0 u (F x) := by
    simpa only [v,w,opticalRawPullback,ContinuousLinearEquiv.trans_apply,formGraphValue_shift]
      using P.value_ae (formGraphShift 0 opticalHalfPeriodPhase u)
  change ∀ᵐ x ∂(volume : Measure Cell), opticalPhaseGradient i (realProfileGraphMul g hg w) x = _
  rw [opticalPhaseGradient_mul]
  filter_upwards [Lp.coeFn_add (realProfileMul g m) ((-Complex.I) • realProfileMul p v),
    Lp.coeFn_smul (-Complex.I) (realProfileMul p v),realProfileMul_ae g m,realProfileMul_ae p v,hM,hV]
    with x hAdd hMul hgx hpx hmx hvx
  change (realProfileMul g m + (-Complex.I) • realProfileMul p v) x = _
  rw [hAdd,Pi.add_apply,hMul,Pi.smul_apply,smul_eq_mul,hgx,hpx,hmx,hvx]
  ring

theorem opticalHalfDensityPullback_axialMomentum_ae_from_phase {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ) (hD : ∀ x i, D x i 0 = if i = 0 then J x else 0)
    (g : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection)) (u : formGraph 0) :
    ∀ᵐ x ∂(volume : Measure Cell), opticalAxialMomentum (opticalHalfDensityPullback P g hg u) x =
      P.phase x * ((g x : ℂ) * (J x : ℂ) * opticalAxialMomentum u (F x) -
        Complex.I * (realProfileDerivative g hg 0 x : ℂ) * formGraphValue 0 u (F x)) := by
  filter_upwards [opticalHalfDensityPullback_phaseGradient_ae P g hg 0 u] with x h
  rw [opticalPhaseGradient_axial] at h
  rw [h,Finset.sum_eq_single 0]
  · have h00 : D x 0 0 = J x := (hD x 0).trans (ite_eq_left rfl)
    simp only [h00,opticalPhaseGradient_axial,mul_assoc]
  · intro j _ hj
    simp only [hD,ite_eq_right hj,Complex.ofReal_zero,zero_mul]
  · simp

end PeriodicAcoustic.Class71

