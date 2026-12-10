import PeriodicAcoustic.Class44DoubleOpticalWinding

/-! The fixed axial optical normalization acts on each transverse slice
by axial pullback and three fixed axial weights. -/

noncomputable section

open Topology UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class39 Class41 Class43

/-- The normalized principal difference and its scalar correction are
fixed weighted combinations of the input and its first axial derivative,
evaluated at the inverse axial optical point. -/
theorem exists_fixedAxialOptical_normalizedSliceWeights
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) :
    let T := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity T.ψ J
    ∃ (wA wU wD : UnitAddCircle → ℝ) (q : UnitAddCircle → UnitAddCircle),
      Continuous wA ∧ Continuous wU ∧ Continuous wD ∧ Continuous q ∧
      ∀ (α : Cell → ℝ), SmoothPeriodicScalar (fun x => (α x : ℂ)) →
        ∀ s (y : TransverseCell),
          let u := axialOpticalTransportedProfile T.ψ J α
          let p := axialCirclePoint (q s) y
          let x := axialCirclePoint s y
          u x = wA s * α p ∧
          axialDensityCorrection u f x =
            wU s * α p + wD s * realCoordinateDeriv 0 α p := by
  dsimp only
  let j := opticalJacobian a₀ (fun _ => 1)
  let T := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let J := axialProfile j
  let f := axialOpticalHalfDensity T.ψ J
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hj := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJlift := axialProfile_lift j hjper
  have hJs := axialProfile_smooth j hjper hj
  have hJpos := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth T.ψ T.smooth_inverse J hJs hJpos
  have hfpos := axialOpticalHalfDensity_pos T.ψ J hJpos
  have hf : DependsOnlyOnAxial f := axialOpticalHalfDensity_axial T hJlift hjper
  let a := axialOpticalTransportedProfile T.ψ J (1 : Cell → ℝ)
  have h1s : SmoothPeriodicScalar (fun x => ((1 : Cell → ℝ) x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => ((1 : Cell → ℝ) (torusProjection x) : ℂ))
    simp only [Pi.one_apply, Complex.ofReal_one, contDiff_const]
  have has : SmoothPeriodicScalar (fun x => (a x : ℂ)) :=
    axialOpticalTransportedProfile_smooth T.ψ T.smooth_inverse J 1 hJs h1s
  have hsection : Continuous (fun s : UnitAddCircle => axialCirclePoint s 0) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact continuous_id
    · exact continuous_const
  let q := firstOpticalInversePoint (axialOpticalChart a₀ (fun _ => 1) ha₀ contDiff_const
    hpos (fun _ => zero_lt_one) hper (fun _ => rfl))
  let A (s : UnitAddCircle) := a (axialCirclePoint s 0)
  let U (s : UnitAddCircle) := axialDensityCorrection a f (axialCirclePoint s 0)
  let D (s : UnitAddCircle) :=
    hjper.lift (q s) * realCoordinateDeriv 0 f (axialCirclePoint s 0) / f (axialCirclePoint s 0)
  have hQuot : IsQuotientMap (fun r : ℝ => (r : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
  have hcj : Continuous hjper.lift := hQuot.continuous_iff.mpr (by
    have h := hj.continuous
    apply h.congr
    intro x
    exact (hjper.lift_coe x).symm)
  have hcq : Continuous q := firstOpticalInversePoint_continuous _
  have hcf : Continuous f := Complex.continuous_re.comp hfs.continuous
  have hdf : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 f x : ℂ)) :=
    coordinateDeriv_ofReal f hfs 0 ▸ hfs.coordinateDerivative 0
  have hcdf : Continuous (realCoordinateDeriv 0 f) := Complex.continuous_re.comp hdf.continuous
  have hcA : Continuous A := (Complex.continuous_re.comp has.continuous).comp hsection
  have hcU : Continuous U := (Complex.continuous_re.comp
    (axialDensityCorrection_smooth a f has hfs hfpos).continuous).comp hsection
  have hcD : Continuous D := ((hcj.comp hcq).mul (hcdf.comp hsection)).div
    (hcf.comp hsection) (fun s => (hfpos (axialCirclePoint s 0)).ne')
  refine ⟨A,U,D,q,hcA,hcU,hcD,hcq,?_⟩
  intro α hα s y
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective s
  subst s
  let chart := axialOpticalChart a₀ (fun _ => 1) ha₀ contDiff_const
    hpos (fun _ => zero_lt_one) hper (fun _ => rfl)
  let t := chart.map.symm r
  let x := axialCirclePoint (r : UnitAddCircle) y
  let x₀ := axialCirclePoint (r : UnitAddCircle) 0
  let x' := axialCirclePoint (t : UnitAddCircle) y
  let u := axialOpticalTransportedProfile T.ψ J α
  have hq : q (r : UnitAddCircle) = (t : UnitAddCircle) := firstOpticalInversePoint_coe chart r
  have hu : u x = (j t)^2 * α x' := axialOpticalTransportedProfile_slice T hJlift α r y
  have ha : a x₀ = (j t)^2 := by
    simpa only [Pi.one_apply, mul_one] using
      axialOpticalTransportedProfile_slice T hJlift (1 : Cell → ℝ) r (0 : TransverseCell)
  have h1 (z : Cell) : realCoordinateDeriv 0 (1 : Cell → ℝ) z = 0 := deriv_const _ _
  have hu' : realCoordinateDeriv 0 u x =
      (2*j t*deriv j t*α x'+(j t)^2*realCoordinateDeriv 0 α x')*(j t)⁻¹ :=
    axialOpticalTransportedProfile_axialDeriv T hJlift (hj.differentiable (by decide)) hjpos α hα r y
  have ha' : realCoordinateDeriv 0 a x₀ = (2*j t*deriv j t)*(j t)⁻¹ := by
    simpa only [Pi.one_apply, h1, mul_zero, mul_one, add_zero] using
      axialOpticalTransportedProfile_axialDeriv T hJlift (hj.differentiable (by decide))
        hjpos (1 : Cell → ℝ) h1s r (0 : TransverseCell)
  have hx : x 0 = x₀ 0 := rfl
  have hf₀ : f x = f x₀ := hf x x₀ hx
  have hf₁ : realCoordinateDeriv 0 f x = realCoordinateDeriv 0 f x₀ := hf.realCoordinateDeriv 0 x x₀ hx
  have hf₂ : realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x =
    realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x₀ := (hf.realCoordinateDeriv 0).realCoordinateDeriv 0 x x₀ hx
  change u x = A (r : UnitAddCircle) * α (axialCirclePoint (q (r : UnitAddCircle)) y) ∧
    axialDensityCorrection u f x =
      U (r : UnitAddCircle) * α (axialCirclePoint (q (r : UnitAddCircle)) y) +
      D (r : UnitAddCircle) * realCoordinateDeriv 0 α (axialCirclePoint (q (r : UnitAddCircle)) y)
  rw [hq]
  refine ⟨hu.trans (congrArg (fun v => v * α x') ha.symm),?_⟩
  change axialDensityCorrection u f x = axialDensityCorrection a f x₀ * α x' +
    (hjper.lift (q (r : UnitAddCircle)) * realCoordinateDeriv 0 f x₀ / f x₀) *
      realCoordinateDeriv 0 α x'
  rw [hq, hjper.lift_coe, axialDensityCorrection, axialDensityCorrection, hu, hu', ha, ha', hf₀,hf₁,hf₂]
  have hjt : j t ≠ 0 := (hjpos t).ne'
  have hft : f x₀ ≠ 0 := (hfpos x₀).ne'
  change _ = (2*j t*deriv j t*(j t)⁻¹*realCoordinateDeriv 0 f x₀ +
      (j t)^2*realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x₀) / f x₀ * α x' +
    j t*realCoordinateDeriv 0 f x₀/f x₀*realCoordinateDeriv 0 α x'
  field_simp [hjt,hft]
  ring

end PeriodicAcoustic.Class44
