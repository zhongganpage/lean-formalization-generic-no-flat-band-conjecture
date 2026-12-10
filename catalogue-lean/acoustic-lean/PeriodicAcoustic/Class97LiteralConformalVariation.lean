import PeriodicAcoustic.Class97MarkedConformalVariation
import PeriodicAcoustic.Class97GraphLiteralAxial

/-! The marked conformal variation holds for the precise source profile. -/

noncomputable section

open UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.Class97

open Class69
open private graphSeedDiagonal graphCosOne from PeriodicAcoustic.Class97GraphLiteralAxial

def literalGraphSeedWeight (x : Cell) : ℝ :=
  graphLiteralProfile (x 1) * graphLiteralProfile (x 2)

private theorem literalGraphProfile_pos (t : UnitAddCircle) : 0 < graphLiteralProfile t := by
  have hn : ‖fourier 1 t‖ = 1 := by simp [fourier_apply]
  have hRe : -(1:ℝ) ≤ (fourier 1 t).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hn)).1
  have hIm : -(1:ℝ) ≤ ((fourier 1 t)^2).im := by
    have hi := Complex.abs_im_le_norm ((fourier 1 t)^2)
    rw [norm_pow, hn, one_pow] at hi
    exact (abs_le.mp hi).1
  unfold graphLiteralProfile
  linarith

theorem graphLiteralField_eq_literalGraphTensor (r : ℝ) :
    graphLiteralField r = literalGraphTensor r literalGraphSeedWeight := by
  unfold graphLiteralField literalGraphTensor
  congr 1
  · funext x
    rw [← pow_mul]
  · funext x i j
    let a := 3 + (fourier 1 (x 0)).re
    have he : graphSeedDiagonal + graphCosOne (x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal ![a,a,a+1] := by
      ext p q
      fin_cases p <;> fin_cases q <;> simp [graphSeedDiagonal, graphCosOne, a]
      ring_nf
    change literalGraphSeedWeight x * (graphSeedDiagonal + graphCosOne (x 0) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j =
      literalGraphSeedWeight x * Matrix.diagonal ![a,a,a+1] i j
    rw [he]

/-- The literal finite-Fourier example has distinct marked conformal
shapes at the two axial slices used in the source. -/
theorem graphLiteralField_no_conformal_slices (r : ℝ) (hr : |r| ≤ 1/20) :
    ¬ ∃ F, MarkedPlaneMetricMap F
      (fun z => ((fieldMatrix (graphLiteralField r) (torusProjection (sliceLift 0 z)))⁻¹).submatrix
        Fin.succ Fin.succ)
      (fun z => ((fieldMatrix (graphLiteralField r) (torusProjection (sliceLift (1/2) z)))⁻¹).submatrix
        Fin.succ Fin.succ) := by
  simp only [graphLiteralField_eq_literalGraphTensor]
  apply literalGraphSlices_no_marked_conformal_map r hr literalGraphSeedWeight
  · intro x y hxy
    simp only [literalGraphSeedWeight, hxy 1 (by decide), hxy 2 (by decide)]
  · exact fun x => mul_pos (literalGraphProfile_pos (x 1)) (literalGraphProfile_pos (x 2))
  · exact fourier_eval_zero _
  · rw [fourier_coe_apply]
    convert Complex.exp_pi_mul_I using 1
    push_cast
    ring_nf

end PeriodicAcoustic.Class97
