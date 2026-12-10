import PeriodicAcoustic.Class39OpticalCoordinate

/-! The axial reference and its bounded potential split exactly from
the varying profile. The correction is controlled in the axial norm. -/

noncomputable section

open Function UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class39

attribute [local instance] circleHaarMeasureSpace

theorem DependsOnlyOnAxial.realCoordinateDeriv {f : Cell → ℝ}
    (hf : DependsOnlyOnAxial f) (j : Fin 3) : DependsOnlyOnAxial (realCoordinateDeriv j f) := by
  intro x y hxy
  have he : (fun t : ℝ => f (x+coordinateShift j t)) = fun t => f (y+coordinateShift j t) := by
    funext t
    apply hf
    simp only [Pi.add_apply,hxy]
  change deriv (fun t : ℝ => f (x+coordinateShift j t)) 0 =
    deriv (fun t : ℝ => f (y+coordinateShift j t)) 0
  rw [he]

theorem axialDensityCorrection_axial (a f : Cell → ℝ)
    (ha : DependsOnlyOnAxial a) (hf : DependsOnlyOnAxial f) :
    DependsOnlyOnAxial (axialDensityCorrection a f) := by
  intro x y hxy
  simp only [axialDensityCorrection,ha x y hxy,hf x y hxy,
    (ha.realCoordinateDeriv 0) x y hxy,(hf.realCoordinateDeriv 0) x y hxy,
    ((hf.realCoordinateDeriv 0).realCoordinateDeriv 0) x y hxy]

/-- The product-rule correction has an exact bound involving only the
size and first axial derivative of the principal coefficient. -/
theorem axialDensityCorrection_abs_le (a f : Cell → ℝ) (x : Cell) :
    |axialDensityCorrection a f x| ≤
      (|realCoordinateDeriv 0 a x| * |realCoordinateDeriv 0 f x| +
        |a x| * |realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x|) / |f x| := by
  rw [axialDensityCorrection,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  simpa only [abs_mul] using abs_add_le (realCoordinateDeriv 0 a x*realCoordinateDeriv 0 f x)
    (a x*realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x)

/-- Both decompositions use the same fixed chart. The scalar reference
potential is purely axial, and the correction is applied only to the
transport of the original perturbation. -/
theorem fixedAxialOptical_correction_split
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
    let a := axialOpticalTransportedProfile D.ψ J α
    let d := axialOpticalTransportedProfile D.ψ J (α-axialProfile a₀)
    let f := axialOpticalHalfDensity D.ψ J
    let W₀ := axialDensityCorrection (fun _ => κ) f
    let U := axialDensityCorrection d f
    DependsOnlyOnAxial W₀ ∧ ∀ x, a x = κ+d x ∧ axialDensityCorrection a f x = W₀ x+U x := by
  dsimp only
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  let a := axialOpticalTransportedProfile D.ψ J α
  let d := axialOpticalTransportedProfile D.ψ J (α-axialProfile a₀)
  let f := axialOpticalHalfDensity D.ψ J
  have hJper : Periodic j 1 := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hJsmooth := axialProfile_smooth j hJper
    (opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one))
  have ha := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J α hJsmooth hα
  have hconst : SmoothPeriodicScalar (fun _ : Cell => (κ : ℂ)) := contDiff_const
  have hsplit (x : Cell) : a x = κ+d x := fixedAxialOptical_profile_split a₀ hper hpos D.ψ α x
  have hd : d = a-(fun _ => κ) := by
    funext x
    change d x = a x-κ
    linarith only [hsplit x]
  refine ⟨axialDensityCorrection_axial (fun _ => κ) f (fun _ _ _ => rfl)
    (axialOpticalHalfDensity_axial D (axialProfile_lift j hJper) hJper),fun x => ⟨hsplit x,?_⟩⟩
  change axialDensityCorrection a f x = axialDensityCorrection (fun _ => κ) f x+axialDensityCorrection d f x
  rw [hd,axialDensityCorrection_sub a (fun _ => κ) f ha hconst]
  ring

end PeriodicAcoustic.Class39

