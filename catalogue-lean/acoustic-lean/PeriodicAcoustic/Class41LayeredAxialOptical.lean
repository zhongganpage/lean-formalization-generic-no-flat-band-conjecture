import PeriodicAcoustic.Class39OpticalSplit
import PeriodicAcoustic.TransverseShear

/-! The fixed axial optical chart for a separated axial reference in a
layered transverse metric. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem realCoordinateDeriv_zero_transverse_mul {v : Cell → ℝ}
    (hv : TransverseFunction v) (u : Cell → ℝ) (x : Cell) :
    realCoordinateDeriv 0 (v*u) x = v x*realCoordinateDeriv 0 u x := by
  have he : (fun t : ℝ => (v*u) (x+coordinateShift 0 t)) =
      fun t : ℝ => v x*u (x+coordinateShift 0 t) := by
    funext t
    have h : v (x+coordinateShift 0 t) = v x := by
      apply hv
      intro j hj
      simp [coordinateShift,Pi.single_eq_of_ne hj]
    rw [Pi.mul_apply,h]
  unfold realCoordinateDeriv
  rw [he]
  exact deriv_const_mul_field (v x)

/-- A transverse multiplier factors out of the axial product-rule
potential. The identity is pointwise. -/
theorem axialDensityCorrection_transverse_mul {v : Cell → ℝ}
    (hv : TransverseFunction v) (u f : Cell → ℝ) (x : Cell) :
    axialDensityCorrection (v*u) f x = v x*axialDensityCorrection u f x := by
  simp only [axialDensityCorrection,realCoordinateDeriv_zero_transverse_mul hv,Pi.mul_apply,div_eq_mul_inv]
  ring

/-- Optical reparametrization in the axial direction preserves a
transverse factor of the principal coefficient. -/
theorem axialOpticalTransportedProfile_transverse_mul
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) {v : Cell → ℝ}
    (hv : TransverseFunction v) (u : Cell → ℝ) :
    axialOpticalTransportedProfile D.ψ J (v*u) =
      v*axialOpticalTransportedProfile D.ψ J u := by
  funext x
  have h := hv (displacementMap D.ψ x) x (D.inverse_transverse x)
  simp only [axialOpticalTransportedProfile,Pi.mul_apply,h]
  ring

/-- The transverse factor of the separated reference remains in both
the normalized axial coefficient and its scalar correction. The
perturbation and its correction use the very same fixed chart. -/
theorem fixedAxialOptical_separated_profile_and_correction
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (v β : Cell → ℝ) (hvt : TransverseFunction v)
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ)))
    (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ))) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
    let α := v*axialProfile a₀+β
    let a := axialOpticalTransportedProfile D.ψ J α
    let d := axialOpticalTransportedProfile D.ψ J β
    let f := axialOpticalHalfDensity D.ψ J
    let W := axialDensityCorrection (fun _ => κ) f
    let U := axialDensityCorrection d f
    DependsOnlyOnAxial W ∧ ∀ x, a x = κ*v x+d x ∧
      axialDensityCorrection a f x = v x*W x+U x := by
  dsimp only
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  let α := v*axialProfile a₀+β
  let a := axialOpticalTransportedProfile D.ψ J α
  let d := axialOpticalTransportedProfile D.ψ J β
  let f := axialOpticalHalfDensity D.ψ J
  let W := axialDensityCorrection (fun _ => κ) f
  let U := axialDensityCorrection d f
  have hjper : Function.Periodic j 1 := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hJsmooth := axialProfile_smooth j hjper
    (opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one))
  have h₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hα : SmoothPeriodicScalar (fun x => (α x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (α (torusProjection x) : ℂ))
    simpa only [α,Pi.add_apply,Pi.mul_apply,Complex.ofReal_add,Complex.ofReal_mul,Function.comp_apply]
      using (hv.mul h₀).add hβ
  have ha := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J α hJsmooth hα
  let aRef : Cell → ℝ := v*(fun _ => κ)
  have haRef : SmoothPeriodicScalar (fun x => (aRef x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (aRef (torusProjection x) : ℂ))
    simpa only [aRef,Pi.mul_apply,Complex.ofReal_mul,Function.comp_apply]
      using hv.mul (contDiff_const (c := (κ : ℂ)))
  have hEq : a = aRef+d := by
    have hRef := axialOpticalTransportedProfile_transverse_mul D hvt (axialProfile a₀)
    rw [axialOpticalTransportedProfile_reference a₀ hper hpos] at hRef
    funext x
    change axialOpticalTransportedProfile D.ψ J (v*axialProfile a₀+β) x = (aRef+d) x
    have hx := congrFun hRef x
    simp only [axialOpticalTransportedProfile,Pi.add_apply,mul_add,d]
    exact congrArg (fun t => t+(J (displacementMap D.ψ x))^2*β (displacementMap D.ψ x)) hx
  have hd : a-aRef = d := by rw [hEq,add_sub_cancel_left]
  have hW : DependsOnlyOnAxial W := axialDensityCorrection_axial _ _ (fun _ _ _ => rfl)
    (axialOpticalHalfDensity_axial D (axialProfile_lift j hjper) hjper)
  change DependsOnlyOnAxial W ∧ ∀ x, a x = κ*v x+d x ∧ axialDensityCorrection a f x = v x*W x+U x
  refine ⟨hW,fun x => ⟨?_,?_⟩⟩
  · rw [hEq,Pi.add_apply]
    exact congrArg (fun z => z+d x) (mul_comm (v x) κ)
  · have he := axialDensityCorrection_sub a aRef f ha haRef x
    rw [hd,show axialDensityCorrection aRef f x = v x*W x from
      axialDensityCorrection_transverse_mul hvt _ _ _] at he
    change U x = _ at he
    linarith only [he]

end PeriodicAcoustic.Class41
