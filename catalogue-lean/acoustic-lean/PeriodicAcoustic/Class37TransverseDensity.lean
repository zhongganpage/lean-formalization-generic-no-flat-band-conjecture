import PeriodicAcoustic.Class37TransverseCoordinateTransport
import PeriodicAcoustic.TransverseShear
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The density of an inverse product chart has a smooth positive square
root, and the square root depends only on the transverse coordinates. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- The positive scalar factor used in the physical density removal. -/
def transverseDensityFactor (ζ : Fin 2 → TransverseCell → ℝ) (x : Cell) : ℝ :=
  Real.sqrt (displacementJacobian (transverseProductDisplacement ζ) x)

theorem transverseDensityFactor_transverse (ζ : Fin 2 → TransverseCell → ℝ) :
    TransverseFunction (transverseDensityFactor ζ) := by
  intro x y h
  have he : transversePoint x = transversePoint y := funext fun j => h j.succ (Fin.succ_ne_zero j)
  simp only [transverseDensityFactor,transverseProductDisplacement_jacobian,he]

theorem transverseDensityFactor_sq (ζ : Fin 2 → TransverseCell → ℝ) (x : Cell) :
    transverseDensityFactor ζ x ^ 2 = displacementJacobian (transverseProductDisplacement ζ) x :=
  Real.sq_sqrt (abs_nonneg _)

private theorem displacementMatrix_entry_smooth {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun y => displacementMatrix χ (torusProjection y) i j) := by
  have h := (hχ.complex_coord i).coordinateDerivative j
  rw [coordinateDeriv_ofReal _ (hχ.complex_coord i)] at h
  have hr := Complex.reCLM.contDiff.comp h
  change ContDiff ℝ ∞ (fun y => ((realCoordinateDeriv j (χ i) (torusProjection y) : ℝ) : ℂ).re) at hr
  simp only [Complex.ofReal_re] at hr
  exact contDiff_const.add hr

private theorem displacementMatrix_det_smooth {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ) :
    ContDiff ℝ ∞ (fun y => Matrix.det (displacementMatrix χ (torusProjection y))) := by
  let h := displacementMatrix_entry_smooth hχ
  have he (y : Phase) := Matrix.det_fin_three (displacementMatrix χ (torusProjection y))
  simp_rw [he]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
      (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub (((h 0 2).mul (h 1 1)).mul (h 2 0))

/-- A smooth inverse pair of transverse lifts has a positive smooth
inverse density factor on the physical torus. -/
theorem transverseDensityFactor_positive_smooth (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η)) :
    (∀ x, 0 < transverseDensityFactor ζ x) ∧
      SmoothPeriodicScalar (fun x => (transverseDensityFactor ζ x : ℂ)) := by
  let χ := transverseProductDisplacement η
  let ψ := transverseProductDisplacement ζ
  have hχ := transverseProductDisplacement_smooth η hη
  have hψ := transverseProductDisplacement_smooth ζ hζ
  have hright := transverseProductDisplacement_leftInverse ζ η hr
  have hρ (x : Cell) : displacementJacobian ψ x ≠ 0 := by
    intro hz
    have h := inverse_displacement_jacobian hψ hχ hright x
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  have hdet (x : Cell) : Matrix.det (displacementMatrix ψ x) ≠ 0 := by
    exact fun h => hρ x (by simp [displacementJacobian,h])
  have hpos (x : Cell) : 0 < displacementJacobian ψ x := lt_of_le_of_ne (abs_nonneg _) (hρ x).symm
  have hρsmooth : ContDiff ℝ ∞ (fun y => displacementJacobian ψ (torusProjection y)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    exact (displacementMatrix_det_smooth hψ).contDiffAt.abs (hdet (torusProjection y))
  exact ⟨fun x => Real.sqrt_pos.mpr (hpos x),Complex.ofRealCLM.contDiff.comp (hρsmooth.sqrt (fun y => hρ _))⟩

end PeriodicAcoustic.Class37
