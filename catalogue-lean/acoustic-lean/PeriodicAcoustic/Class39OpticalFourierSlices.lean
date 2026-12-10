import PeriodicAcoustic.Class39OpticalSplit
import PeriodicAcoustic.Class37AxialSliceFourier
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Literal first axial differentiation and transverse Fourier extraction
through the fixed optical chart. -/

noncomputable section

set_option maxHeartbeats 1000000

open Function MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class39

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem exists_axialOptical_slice_lift (s : ℝ) (y : TransverseCell) :
    ∃ x : Phase, x 0 = s ∧ torusProjection x = axialCirclePoint (s : UnitAddCircle) y := by
  obtain ⟨u,hu⟩ := torusProjection_quotient.surjective (axialCirclePoint (s : UnitAddCircle) y)
  let x := Function.update u 0 s
  refine ⟨x,Function.update_self ..,?_⟩
  funext i
  by_cases hi : i = 0
  · subst i
    change ((x 0 : ℝ) : UnitAddCircle) = (s : UnitAddCircle)
    simp [x]
  · change ((x i : ℝ) : UnitAddCircle) = axialCirclePoint (s : UnitAddCircle) y i
    rw [show x i = u i from Function.update_of_ne hi _ _,← hu]
    rfl

/-- A slice at the optical coordinate (s) comes from the slice at the
inverse optical coordinate and retains the same transverse point. -/
theorem axialOptical_inverse_slice
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (s : ℝ) (y : TransverseCell) :
    displacementMap D.ψ (axialCirclePoint (s : UnitAddCircle) y) =
      axialCirclePoint ((C.map.symm s : ℝ) : UnitAddCircle) y := by
  obtain ⟨x,hx,h⟩ := exists_axialOptical_slice_lift s y
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [← h,← displacementLift_descends,D.inverse_lift]
    simp [torusProjection,axialCoordinateLift,hx,axialCirclePoint]
  · exact D.inverse_transverse _ i.succ (Fin.succ_ne_zero i)

private theorem axialOptical_J_slice {j : ℝ → ℝ} {J : Cell → ℝ}
    (hJ : ∀ y : Phase, J (torusProjection y) = j (y 0)) (t : ℝ) (y : TransverseCell) :
    J (axialCirclePoint (t : UnitAddCircle) y) = j t := by
  obtain ⟨x,hx,h⟩ := exists_axialOptical_slice_lift t y
  rw [← h,hJ,hx]

theorem axialOpticalTransportedProfile_slice
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ y : Phase, J (torusProjection y) = j (y 0)) (α : Cell → ℝ) (s : ℝ) (y : TransverseCell) :
    axialOpticalTransportedProfile D.ψ J α (axialCirclePoint (s : UnitAddCircle) y) =
      (j (C.map.symm s))^2*α (axialCirclePoint ((C.map.symm s : ℝ) : UnitAddCircle) y) := by
  rw [axialOpticalTransportedProfile,axialOptical_inverse_slice D,axialOptical_J_slice hJ]

private theorem axialCirclePoint_add_real (s t : ℝ) (y : TransverseCell) :
    axialCirclePoint ((s+t : ℝ) : UnitAddCircle) y =
      axialCirclePoint (s : UnitAddCircle) y+coordinateShift 0 t := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [axialCirclePoint,coordinateShift]
  · simp [axialCirclePoint,coordinateShift]

private theorem deriv_axialCirclePoint {u : Cell → ℝ} {t v : ℝ} {y : TransverseCell}
    (h : HasDerivAt (fun s : ℝ => u (axialCirclePoint (s : UnitAddCircle) y)) v t) :
    realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y) = v := by
  have hh := (show HasDerivAt (fun s : ℝ => u (axialCirclePoint (s : UnitAddCircle) y)) v (0+t) from
    by simpa only [zero_add] using h).comp_add_const 0 t
  have he : (fun z : ℝ => u (axialCirclePoint ((z+t : ℝ) : UnitAddCircle) y)) =
      fun z => u (axialCirclePoint (t : UnitAddCircle) y+coordinateShift 0 z) := by
    funext z
    rw [add_comm z t,axialCirclePoint_add_real]
  rw [he] at hh
  exact hh.deriv

private theorem hasDerivAt_axialCirclePoint {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (t : ℝ) (y : TransverseCell) :
    HasDerivAt (fun s : ℝ => u (axialCirclePoint (s : UnitAddCircle) y))
      (realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y)) t := by
  have h := hu.hasDerivAt_translate (axialCirclePoint (t : UnitAddCircle) y) 0 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hu 0] at h
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have ht : HasDerivAt (fun s : ℝ => u (axialCirclePoint ((t+s : ℝ) : UnitAddCircle) y))
      (realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y)) (t-t) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re,sub_self,axialCirclePoint_add_real] using hh
  have he (s : ℝ) : t+(s-t) = s := by ring
  simpa only [he] using ht.comp_sub_const t t

/-- The derivative of the transported axial coefficient uses only the
old axial derivative and the derivative of the fixed optical Jacobian. -/
theorem axialOpticalTransportedProfile_axialDeriv
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ y : Phase, J (torusProjection y) = j (y 0))
    (hj : Differentiable ℝ j) (hjpos : ∀ t, 0 < j t)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (s : ℝ) (y : TransverseCell) :
    let t := C.map.symm s
    let x := axialCirclePoint (t : UnitAddCircle) y
    realCoordinateDeriv 0 (axialOpticalTransportedProfile D.ψ J α) (axialCirclePoint (s : UnitAddCircle) y) =
      (2*j t*deriv j t*α x+(j t)^2*realCoordinateDeriv 0 α x)*(j t)⁻¹ := by
  dsimp only
  let t := C.map.symm s
  let x := axialCirclePoint (t : UnitAddCircle) y
  have hd := C.inverse_deriv s (hjpos t).ne'
  have hjd := ((hj t).hasDerivAt.pow 2)
  have ha := hasDerivAt_axialCirclePoint hα t y
  have hprod := hjd.mul ha
  change HasDerivAt (fun v : ℝ => (j v)^2*α (axialCirclePoint (v : UnitAddCircle) y))
    ((2 : ℝ)*(j t)^1*deriv j t*α x+(j t)^2*realCoordinateDeriv 0 α x) t at hprod
  rw [pow_one] at hprod
  apply deriv_axialCirclePoint
  have he : (fun v : ℝ => axialOpticalTransportedProfile D.ψ J α (axialCirclePoint (v : UnitAddCircle) y)) =
      (fun v : ℝ => (j v)^2*α (axialCirclePoint (v : UnitAddCircle) y)) ∘ C.map.symm :=
    funext fun v => axialOpticalTransportedProfile_slice D hJ α v y
  rw [he]
  exact hprod.comp s hd

/-- Fourier extraction in the transverse coordinates on an axial slice. -/
def opticalTransverseSliceCoeff (u : Cell → ℝ) (s : UnitAddCircle) (q : TransverseIndex) : ℂ :=
  mFourierCoeff (fun y => (u (axialCirclePoint s y) : ℂ)) q

/-- A fixed transverse coefficient is transported by the same axial
change of variables and scalar factor as the physical profile. -/
theorem axialOpticalTransportedProfile_transverseSliceCoeff
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ y : Phase, J (torusProjection y) = j (y 0))
    (α : Cell → ℝ) (s : ℝ) (q : TransverseIndex) :
    opticalTransverseSliceCoeff (axialOpticalTransportedProfile D.ψ J α) (s : UnitAddCircle) q =
      (((j (C.map.symm s))^2 : ℝ) : ℂ) *
        opticalTransverseSliceCoeff α ((C.map.symm s : ℝ) : UnitAddCircle) q := by
  simp only [opticalTransverseSliceCoeff,axialOpticalTransportedProfile_slice D hJ,Complex.ofReal_mul,
    mFourierCoeff,smul_eq_mul]
  simp_rw [mul_left_comm _ ((((j (C.map.symm s))^2 : ℝ) : ℂ)),integral_const_mul]

end PeriodicAcoustic.Class39

