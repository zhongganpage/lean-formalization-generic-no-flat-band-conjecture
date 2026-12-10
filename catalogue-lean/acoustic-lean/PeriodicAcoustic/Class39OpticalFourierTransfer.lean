import PeriodicAcoustic.Class39OpticalFourierSlices

/-! The exact transverse Fourier transformation of the transported
coefficient, its first axial derivative, and its scalar correction. -/

noncomputable section

set_option maxHeartbeats 1300000

open Filter MeasureTheory UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class39

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace
local instance opticalSliceCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem continuous_opticalSlice (s : UnitAddCircle) :
    Continuous (fun y : TransverseCell => axialCirclePoint s y) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j

private theorem continuous_realDerivative {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    Continuous (realCoordinateDeriv 0 u) := by
  have hh := (hu.coordinateDerivative 0).continuous
  rw [coordinateDeriv_ofReal u hu 0] at hh
  exact Complex.continuous_re.comp hh

/-- Transverse Fourier extraction preserves a fixed linear combination
of continuous functions on an axial slice. -/
theorem opticalTransverseSliceCoeff_linear_of_slice
    (u v w : Cell → ℝ) (hu : Continuous u) (hv : Continuous v)
    (s : UnitAddCircle) (q : TransverseIndex) (c d : ℝ)
    (hw : ∀ y : TransverseCell, w (axialCirclePoint s y) =
      c*u (axialCirclePoint s y)+d*v (axialCirclePoint s y)) :
    opticalTransverseSliceCoeff w s q = (c : ℂ)*opticalTransverseSliceCoeff u s q+
      (d : ℂ)*opticalTransverseSliceCoeff v s q := by
  let f (y : TransverseCell) := mFourier (-q) y*(u (axialCirclePoint s y) : ℂ)
  let g (y : TransverseCell) := mFourier (-q) y*(v (axialCirclePoint s y) : ℂ)
  have hf : Continuous f := (mFourier (-q)).continuous.mul
    (Complex.continuous_ofReal.comp (hu.comp (continuous_opticalSlice s)))
  have hg : Continuous g := (mFourier (-q)).continuous.mul
    (Complex.continuous_ofReal.comp (hv.comp (continuous_opticalSlice s)))
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  change (∫ y : TransverseCell, mFourier (-q) y*(w (axialCirclePoint s y) : ℂ)) =
      (c : ℂ)*(∫ y, f y)+(d : ℂ)*(∫ y, g y)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hfi.const_mul _) (hgi.const_mul _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change mFourier (-q) y*(w (axialCirclePoint s y) : ℂ) = (c : ℂ)*f y+(d : ℂ)*g y
  rw [hw y]
  simp only [f,g,Complex.ofReal_add,Complex.ofReal_mul]
  ring

/-- A transported first axial derivative has two transverse Fourier terms,
with coefficients coming solely from the fixed axial chart. -/
theorem axialOpticalTransportedProfile_axialDeriv_transverseSliceCoeff
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ y : Phase, J (torusProjection y) = j (y 0))
    (hj : Differentiable ℝ j) (hjpos : ∀ t, 0 < j t)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (s : ℝ) (q : TransverseIndex) :
    let t := C.map.symm s
    opticalTransverseSliceCoeff (realCoordinateDeriv 0 (axialOpticalTransportedProfile D.ψ J α))
      (s : UnitAddCircle) q =
      ((2*j t*deriv j t*(j t)⁻¹ : ℝ) : ℂ)*opticalTransverseSliceCoeff α (t : UnitAddCircle) q+
      (((j t)^2*(j t)⁻¹ : ℝ) : ℂ)*opticalTransverseSliceCoeff (realCoordinateDeriv 0 α) (t : UnitAddCircle) q := by
  dsimp only
  let t := C.map.symm s
  let c := 2*j t*deriv j t*(j t)⁻¹
  let d := (j t)^2*(j t)⁻¹
  let w : Cell → ℝ := fun x => c*α x+d*realCoordinateDeriv 0 α x
  have he (y : TransverseCell) :
      realCoordinateDeriv 0 (axialOpticalTransportedProfile D.ψ J α) (axialCirclePoint (s : UnitAddCircle) y) =
        w (axialCirclePoint (t : UnitAddCircle) y) := by
    rw [axialOpticalTransportedProfile_axialDeriv D hJ hj hjpos α hα]
    dsimp [w,c,d,t]
    ring
  have hcoeff :
      opticalTransverseSliceCoeff (realCoordinateDeriv 0 (axialOpticalTransportedProfile D.ψ J α))
        (s : UnitAddCircle) q = opticalTransverseSliceCoeff w (t : UnitAddCircle) q := by
    simp only [opticalTransverseSliceCoeff,he]
  rw [hcoeff]
  exact opticalTransverseSliceCoeff_linear_of_slice α (realCoordinateDeriv 0 α) w
    (Complex.continuous_re.comp hα.continuous) (continuous_realDerivative hα) _ q c d (fun _ => rfl)

/-- The scalar correction has the same transverse Fourier linearity on
each slice, with weights fixed by the axial half-density. -/
theorem axialDensityCorrection_transverseSliceCoeff
    (a f : Cell → ℝ) (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hf : DependsOnlyOnAxial f) (s : UnitAddCircle) (q : TransverseIndex) :
    let x := axialCirclePoint s 0
    opticalTransverseSliceCoeff (axialDensityCorrection a f) s q =
      ((realCoordinateDeriv 0 f x/f x : ℝ) : ℂ) *
        opticalTransverseSliceCoeff (realCoordinateDeriv 0 a) s q+
      ((realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x/f x : ℝ) : ℂ) *
        opticalTransverseSliceCoeff a s q := by
  dsimp only
  apply opticalTransverseSliceCoeff_linear_of_slice (realCoordinateDeriv 0 a) a _ (continuous_realDerivative ha)
    (Complex.continuous_re.comp ha.continuous)
  intro y
  let x := axialCirclePoint s (0 : TransverseCell)
  have hx : axialCirclePoint s y 0 = x 0 := rfl
  rw [axialDensityCorrection,hf _ _ hx,(hf.realCoordinateDeriv 0) _ _ hx,
    ((hf.realCoordinateDeriv 0).realCoordinateDeriv 0) _ _ hx]
  dsimp [x]
  ring

end PeriodicAcoustic.Class39

