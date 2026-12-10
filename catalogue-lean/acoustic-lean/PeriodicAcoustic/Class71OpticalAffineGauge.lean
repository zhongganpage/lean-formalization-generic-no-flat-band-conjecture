import PeriodicAcoustic.Class71OpticalPhysicalCongruence
import PeriodicAcoustic.AffineRellichInputs

/-! The real scalar gauge correction depends affinely on the material
coefficient. In particular it is quadratic in the transverse scale. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class71

attribute [local instance] circleHaarMeasureSpace

private theorem optical_scalarMomentum_add_mul (f g : Cell → ℂ)
    (hf : SmoothPeriodicScalar f) (hg : SmoothPeriodicScalar g)
    (t : ℝ) (i : Fin 3) (x : Cell) :
    scalarMomentum i (fun y => f y+(t : ℂ)*g y) x =
      scalarMomentum i f x+(t : ℂ)*scalarMomentum i g x := by
  have hF := hf.hasDerivAt_translate x i 0
  have hG := hg.hasDerivAt_translate x i 0
  have hS : SmoothPeriodicScalar (fun y => f y+(t : ℂ)*g y) := by
    change ContDiff ℝ ∞ (fun z : Phase => f (torusProjection z)+(t : ℂ)*g (torusProjection z))
    exact hf.add (contDiff_const.mul hg)
  have h := hS.hasDerivAt_translate x i 0
  rw [coordinateShift_zero,add_zero] at hF hG h
  have he : coordinateDeriv i (fun y => f y+(t : ℂ)*g y) x =
      coordinateDeriv i f x+(t : ℂ)*coordinateDeriv i g x :=
    h.unique (hF.add (hG.const_mul (t : ℂ)))
  simp only [scalarMomentum,he]
  ring

private theorem optical_scalarPhysicalFlux_affine (B C : Field) (f : Cell → ℝ) (t : ℝ) (i : Fin 3) :
    scalarPhysicalFlux (affineField B C t) f i =
      fun x => scalarPhysicalFlux B f i x+(t : ℂ)*scalarPhysicalFlux C f i x := by
  funext x
  simp only [scalarPhysicalFlux,affineField,Complex.ofReal_add,Complex.ofReal_mul,add_mul,
    Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]

theorem opticalGaugeCorrection_affine (B C : Field) (f : Cell → ℝ) (t : ℝ)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hC : ∀ i j, SmoothPeriodicScalar (fun x => (C x i j : ℂ)))
    (hBC : ∀ i j, SmoothPeriodicScalar (fun x => (affineField B C t x i j : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfPos : ∀ x, 0 < f x) :
    opticalGaugeCorrection (affineField B C t) f hBC hf hfPos =
      opticalGaugeCorrection B f hB hf hfPos + t • opticalGaugeCorrection C f hC hf hfPos := by
  ext x
  change -(∑ i, scalarMomentum i (scalarPhysicalFlux (affineField B C t) f i) x).re/f x =
    -(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x).re/f x +
      t*(-(∑ i, scalarMomentum i (scalarPhysicalFlux C f i) x).re/f x)
  have he (i : Fin 3) :
      scalarMomentum i (scalarPhysicalFlux (affineField B C t) f i) x =
        scalarMomentum i (scalarPhysicalFlux B f i) x+(t : ℂ)*scalarMomentum i (scalarPhysicalFlux C f i) x := by
    rw [optical_scalarPhysicalFlux_affine]
    exact optical_scalarMomentum_add_mul _ _ (smooth_scalarPhysicalFlux B f hB hf i)
      (smooth_scalarPhysicalFlux C f hC hf i) t i x
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end PeriodicAcoustic.Class71

