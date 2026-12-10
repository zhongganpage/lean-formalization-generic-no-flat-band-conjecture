import PeriodicAcoustic.Class40HighEnergyShellCompression
import PeriodicAcoustic.Class39RepetitionProfile

/-! The fixed axial Haar reference makes the transverse mean vanish
exactly for both terms of the bounded omitted crossing. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem opticalTransverseSliceCoeff_sub_haarReference_zero (α : Cell → ℝ)
    (hα : Continuous α) (s : UnitAddCircle) :
    opticalTransverseSliceCoeff (α-axialProfile (transverseHaarReference α)) s 0 = 0 := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective s
  let a := transverseHaarReference α
  have hper := transverseHaarReference_periodic α
  have hAxis (y : TransverseCell) :
      axialProfile (transverseHaarReference α) (axialCirclePoint (t : UnitAddCircle) y) =
        transverseHaarReference α t := by
    obtain ⟨x,hx⟩ := torusProjection_quotient.surjective (axialCirclePoint (t : UnitAddCircle) y)
    let z : Phase := Fin.cases t (fun i => x i.succ)
    have hz : torusProjection z = axialCirclePoint (t : UnitAddCircle) y := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact congrFun hx j.succ
    rw [← hz,axialProfile_lift (transverseHaarReference α) hper]
    rfl
  have hc : Continuous (fun y : TransverseCell => (α (axialCirclePoint (t : UnitAddCircle) y) : ℂ)) :=
    Complex.continuous_ofReal.comp (hα.comp (continuous_axialCirclePoint_right _))
  simp only [opticalTransverseSliceCoeff,mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,
    one_smul,Pi.sub_apply,Complex.ofReal_sub,hAxis]
  rw [integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _),integral_const,probReal_univ,one_smul]
  have hi : (∫ y : TransverseCell, (α (axialCirclePoint (t : UnitAddCircle) y) : ℂ)) = (a t : ℂ) :=
    integral_ofReal
  rw [hi,sub_self]

/-- After the optical change based on the transverse Haar reference,
the transformed principal difference and scalar correction both have
exactly zero transverse Fourier mode for every axial index. -/
theorem fixedAxialOptical_haarReference_zero_transverse
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hpos : ∀ t, 0 < transverseHaarReference α t) (n : ℤ) :
    let a := transverseHaarReference α
    let D := fixedAxialOpticalDisplacement a (transverseHaarReference_smooth α hα)
      (transverseHaarReference_periodic α) hpos
    let J := axialProfile (opticalJacobian a (fun _ => 1))
    let f := axialOpticalHalfDensity D.ψ J
    let d := axialOpticalTransportedProfile D.ψ J (α-axialProfile a)
    let U := axialDensityCorrection d f
    axialProfileCoeff d (Fin.cases n 0) = 0 ∧ axialProfileCoeff U (Fin.cases n 0) = 0 := by
  dsimp only
  let a := transverseHaarReference α
  let hsa := transverseHaarReference_smooth α hα
  let hper := transverseHaarReference_periodic α
  let β := α-axialProfile a
  have hRef : SmoothPeriodicScalar (fun x => (axialProfile a x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a hper hsa)
  have hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact hα.sub hRef
  have hMean (s : UnitAddCircle) : opticalTransverseSliceCoeff β s 0 = 0 :=
    opticalTransverseSliceCoeff_sub_haarReference_zero α (Complex.continuous_re.comp hα.continuous) s
  have hDeriv (s : UnitAddCircle) : opticalTransverseSliceCoeff (realCoordinateDeriv 0 β) s 0 = 0 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [← opticalTransverseSliceCoeff_deriv β hβ 0 t,show (fun u : ℝ =>
      opticalTransverseSliceCoeff β (u : UnitAddCircle) 0) = (fun _ => 0) from funext (fun _ => hMean _),deriv_const]
  have hconst : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  have hU₀ : TendstoUniformly (fun (_ : ℕ) s => opticalTransverseSliceCoeff β s 0) 0 atTop := by
    simp only [hMean]
    exact hconst.tendstoUniformly_const
  have hU₁ : TendstoUniformly (fun (_ : ℕ) s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 β) s 0) 0 atTop := by
    simp only [hDeriv]
    exact hconst.tendstoUniformly_const
  have h := fixedAxialOptical_corrections_joint_fourier_tendsto_zero atTop a hsa hper hpos
    (fun _ : ℕ => α) (fun _ => hα) 0 hU₀ hU₁ n
  exact ⟨tendsto_nhds_unique tendsto_const_nhds h.1,tendsto_nhds_unique tendsto_const_nhds h.2⟩

end PeriodicAcoustic.Class40
