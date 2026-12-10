import PeriodicAcoustic.Class41FastOpticalProfiles
import PeriodicAcoustic.Class39OpticalFourierSlices

/-! The fixed axial optical chart preserves the factored slow
coefficient and the vanishing first-transverse mean. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem derivative_firstSection (u : UnitAddCircle) (g : Cell → ℝ) (x : Cell) :
    realCoordinateDeriv 0 (fun y : Cell => g ![y 0,u,0]) x =
      realCoordinateDeriv 0 g ![x 0,u,0] := by
  unfold realCoordinateDeriv
  congr 1
  funext s
  apply congrArg g
  funext i
  fin_cases i <;> simp [coordinateShift]

private theorem zero_fourierCoeff_of_realMean (g : UnitAddCircle → ℝ)
    (hm : (∫ u : UnitAddCircle, g u) = 0) :
    fourierCoeff (fun u => (g u : ℂ)) 0 = 0 := by
  unfold fourierCoeff
  simp only [neg_zero, fourier_zero, one_smul]
  change (∫ u : UnitAddCircle, (g u : ℂ)) = 0
  have hi : (∫ u : UnitAddCircle, (g u : ℂ)) = Complex.ofReal (∫ u : UnitAddCircle, g u) :=
    integral_ofReal
  rw [hi, hm, Complex.ofReal_zero]

set_option maxHeartbeats 2800000 in
/-- The normalized slow symbols have the exact factor (B(z)). Their
factors have zero first-transverse mean on every axial slice. -/
theorem fixedAxialOptical_layeredSlow_factor_and_zeroMode
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (B : UnitAddCircle → ℝ) (wslow : Cell → ℝ)
    (hwslow : SmoothPeriodicScalar (fun x => (wslow x : ℂ)))
    (hLast : ∀ x : Cell, wslow ![x 0,x 1,0] = wslow x)
    (hMean : ∀ t : UnitAddCircle, (∫ u : UnitAddCircle, wslow ![t,u,0]) = 0) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity D.ψ J
    let d₀ := axialOpticalTransportedProfile D.ψ J wslow
    let U₀ := axialDensityCorrection d₀ f
    let d := axialOpticalTransportedProfile D.ψ J (fun x => B (x 2)*wslow x)
    let U := axialDensityCorrection d f
    (∀ x : Cell, d x = B (x 2)*d₀ ![x 0,x 1,0]) ∧
    (∀ x : Cell, U x = B (x 2)*U₀ ![x 0,x 1,0]) ∧
    (∀ t : UnitAddCircle, fourierCoeff (fun X => (d₀ ![t,X,0] : ℂ)) 0 = 0) ∧
    (∀ t : UnitAddCircle, fourierCoeff (fun X => (U₀ ![t,X,0] : ℂ)) 0 = 0) ∧
    SmoothPeriodicScalar (fun x => (d₀ x : ℂ)) ∧
    SmoothPeriodicScalar (fun x => (U₀ x : ℂ)) := by
  dsimp only
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity D.ψ J
  let d₀ := axialOpticalTransportedProfile D.ψ J wslow
  let U₀ := axialDensityCorrection d₀ f
  let Ω (x : UnitAddTorus (Fin 4)) : ℝ := wslow ![x 1,x 0,0]
  have hΩ : ContDiff ℝ ∞ (Ω ∘ fastTorusProjection) := by
    let T (x : Fin 4 → ℝ) : Phase := ![x 1,x 0,0]
    have hT : ContDiff ℝ ∞ T := by
      apply contDiff_pi.mpr
      intro k
      fin_cases k
      · exact contDiff_apply ℝ ℝ (1 : Fin 4)
      · exact contDiff_apply ℝ ℝ (0 : Fin 4)
      · exact contDiff_const
    have hwslowR : ContDiff ℝ ∞ (wslow ∘ torusProjection) := by
      simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
        Complex.reCLM.contDiff.comp hwslow
    have hEq : Ω ∘ fastTorusProjection = (wslow ∘ torusProjection) ∘ T := by
      funext x
      apply congrArg wslow
      funext i
      fin_cases i <;> simp [T,torusProjection,fastTorusProjection]
    rw [hEq]
    exact hwslowR.comp hT
  have hΩMean (x : Cell) : (∫ u : UnitAddCircle, Ω (fastCirclePoint x u)) = 0 := hMean (x 0)
  obtain ⟨_,_,hDMean,hUMean,hWind⟩ :=
    fixedAxialOptical_normalized_fastProfiles a₀ ha₀ hper hpos Ω hΩ hΩMean
  let Dfast := opticalFastProfile D.ψ J Ω
  let Ufast := fastDensityCorrection Dfast f
  have hOne : (fun x : Cell => Ω (fastCirclePoint x (1 • x 1))) = wslow := by
    funext x
    change wslow ![x 0,1 • x 1,0] = wslow x
    rw [one_nsmul,hLast]
  have hdWind : (fun x : Cell => Dfast (fastCirclePoint x (1 • x 1))) = d₀ := by
    simpa only [hOne] using (hWind 1).1
  have hUWind : (fun x : Cell => Ufast (fastCirclePoint x (1 • x 1))) = U₀ := by
    simpa only [hOne] using (hWind 1).2
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJlift := axialProfile_lift j hjper
  have hJs := axialProfile_smooth j hjper hjs
  have hJp := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJs hJp
  have hfp := axialOpticalHalfDensity_pos D.ψ J hJp
  have hfa : DependsOnlyOnAxial f := axialOpticalHalfDensity_axial D hJlift hjper
  have hds := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J wslow hJs hwslow
  have hUs := axialDensityCorrection_smooth d₀ f hds hfs hfp
  have hDslice (x : Cell) (u : UnitAddCircle) :
      Dfast (fastCirclePoint x u) = d₀ ![x 0,u,0] := by
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (x 0)
    have hx : x = axialCirclePoint (r : UnitAddCircle) (transversePoint x) := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      exact hr.symm
    change opticalFastProfile D.ψ J Ω (fastCirclePoint x u) = d₀ ![x 0,u,0]
    rw [opticalFastProfile_slice,hx]
    change axialOpticalTransportedProfile D.ψ J (fun y : Cell => wslow ![y 0,u,0])
        (axialCirclePoint (r : UnitAddCircle) (transversePoint x)) =
      axialOpticalTransportedProfile D.ψ J wslow (axialCirclePoint (r : UnitAddCircle) ![u,0])
    rw [axialOpticalTransportedProfile_slice D hJlift,axialOpticalTransportedProfile_slice D hJlift]
    rfl
  have hUslice (x : Cell) (u : UnitAddCircle) :
      Ufast (fastCirclePoint x u) = U₀ ![x 0,u,0] := by
    change fastDensityCorrection Dfast f (fastCirclePoint x u) = U₀ ![x 0,u,0]
    rw [fastDensityCorrection_slice,show (fun y : Cell => Dfast (fastCirclePoint y u)) =
        (fun y : Cell => d₀ ![y 0,u,0]) from funext fun y => hDslice y u]
    have hx : x 0 = (![x 0,u,0] : Cell) 0 := rfl
    change axialDensityCorrection (fun y : Cell => d₀ ![y 0,u,0]) f x =
      axialDensityCorrection d₀ f ![x 0,u,0]
    simp only [axialDensityCorrection,derivative_firstSection,hfa x _ hx,
      (hfa.realCoordinateDeriv 0) x _ hx,((hfa.realCoordinateDeriv 0).realCoordinateDeriv 0) x _ hx]
  let v (x : Cell) := B (x 2)
  have hvt : TransverseFunction v := fun _ _ h => congrArg B (h 2 (by decide))
  have hdLast (x : Cell) : d₀ x = d₀ ![x 0,x 1,0] := by
    rw [← congrFun hdWind x]
    simpa only [one_nsmul] using hDslice x (x 1)
  have hULast (x : Cell) : U₀ x = U₀ ![x 0,x 1,0] := by
    rw [← congrFun hUWind x]
    simpa only [one_nsmul] using hUslice x (x 1)
  refine ⟨?_,?_,?_,?_,hds,hUs⟩
  · intro x
    change axialOpticalTransportedProfile D.ψ J (v*wslow) x = v x*d₀ ![x 0,x 1,0]
    rw [axialOpticalTransportedProfile_transverse_mul D hvt wslow,Pi.mul_apply]
    exact congrArg (v x*·) (hdLast x)
  · intro x
    change axialDensityCorrection (axialOpticalTransportedProfile D.ψ J (v*wslow)) f x =
      v x*U₀ ![x 0,x 1,0]
    rw [axialOpticalTransportedProfile_transverse_mul D hvt wslow,axialDensityCorrection_transverse_mul hvt]
    exact congrArg (v x*·) (hULast x)
  · intro t
    apply zero_fourierCoeff_of_realMean
    have hh : (∫ u : UnitAddCircle, Dfast (fastCirclePoint ![t,0,0] u)) = 0 :=
      hDMean ![t,0,0]
    simp_rw [hDslice] at hh
    exact hh
  · intro t
    apply zero_fourierCoeff_of_realMean
    have hh : (∫ u : UnitAddCircle, Ufast (fastCirclePoint ![t,0,0] u)) = 0 :=
      hUMean ![t,0,0]
    simp_rw [hUslice] at hh
    exact hh

end PeriodicAcoustic.Class42
