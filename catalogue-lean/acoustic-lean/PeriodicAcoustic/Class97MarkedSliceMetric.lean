import PeriodicAcoustic.Class97PhysicalSliceAspect
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The inverse angular metric of the literal graph seed is a marked product metric. -/

noncomputable section

open UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class97

open private literalGraphTensor_matrices from PeriodicAcoustic.Class97PhysicalSliceAspect

private theorem graphSliceMatrix_det (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (graphSliceMatrix a b d).det =
      graphSliceAxial a b d * graphSliceSchur a b d * (a+b+2) := by
  have hx : 0 < graphSliceAxial a b d :=
    add_pos_of_pos_of_nonneg (add_pos ha hb) (mul_nonneg hb.le (sq_nonneg _))
  rw [graphSliceMatrix, Matrix.det_fin_three]
  change graphSliceAxial a b d * (a+b) * (a+b+2) -
      graphSliceAxial a b d * 0 * 0 - b*d*(b*d)*(a+b+2) +
      b*d*0*0 + 0*(b*d)*0 - 0*(a+b)*0 = _
  unfold graphSliceSchur
  field_simp [hx.ne']
  ring

theorem graphSliceMatrix_inverse_angular (a b d s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) :
    ((s • graphSliceMatrix a b d)⁻¹).submatrix Fin.succ Fin.succ =
      (s * (a+b+2))⁻¹ • Matrix.diagonal ![graphSliceAspectSq a b d, 1] := by
  have hax : 0 < graphSliceAxial a b d :=
    add_pos_of_pos_of_nonneg (add_pos ha hb) (mul_nonneg hb.le (sq_nonneg _))
  have hSchur : 0 < graphSliceSchur a b d := graphSliceSchur_pos _ _ _ ha hb
  have hsum : 0 < a+b+2 := by positivity
  have hsDet : ((s • graphSliceMatrix a b d) : Matrix (Fin 3) (Fin 3) ℝ).det =
      s^3 * (graphSliceAxial a b d * graphSliceSchur a b d * (a+b+2)) := by
    rw [Matrix.det_smul, graphSliceMatrix_det a b d ha hb]
    rfl
  rw [Matrix.inv_def, Ring.inverse_eq_inv, hsDet, Matrix.adjugate_smul, graphSliceMatrix,
    Matrix.adjugate_fin_three_of]
  ext i j
  fin_cases i <;> fin_cases j
  · change (s^3 * (graphSliceAxial a b d * graphSliceSchur a b d * (a+b+2)))⁻¹ *
      (s^2 * (graphSliceAxial a b d * (a+b+2) - 0*0)) =
        (s*(a+b+2))⁻¹ * graphSliceAspectSq a b d
    unfold graphSliceAspectSq
    field_simp [hs.ne', hax.ne', hSchur.ne', hsum.ne']
    ring
  · simp
  · simp
  · change (s^3 * (graphSliceAxial a b d * graphSliceSchur a b d * (a+b+2)))⁻¹ *
      (s^2 * (graphSliceAxial a b d * (a+b) - b*d*(b*d))) =
        (s*(a+b+2))⁻¹ * 1
    have hminor : graphSliceAxial a b d * (a+b) - b*d*(b*d) =
        graphSliceAxial a b d * graphSliceSchur a b d := by
      unfold graphSliceSchur
      field_simp [hax.ne']
    rw [hminor]
    field_simp [hs.ne', hax.ne', hSchur.ne', hsum.ne']

/-- No dependency on the positive seed weight remains in the normalized
marked angular metric. -/
theorem literalGraphTensor_inverse_angular (r : ℝ) (hr : |r| < 1)
    (h : Cell → ℝ) (hh : TransverseFunction h) (hpos : ∀ x, 0 < h x) (x : Cell) :
    ∃ c : ℝ, 0 < c ∧ ((fieldMatrix (literalGraphTensor r h) x)⁻¹).submatrix Fin.succ Fin.succ =
      c • Matrix.diagonal ![transverseSchurAspectSq (literalGraphTensor r h) x, 1] := by
  let a := 3 + (fourier 1 (x 0)).re
  let b := 3 + (fourier 1 (graphMirror (argumentHalfGraph (oneGraphPolynomial r)) x 0)).re
  let d := realCoordinateDeriv 1 (fun y => 2 * argumentHalfGraph (oneGraphPolynomial r) y) x
  let s := ‖oneGraphPolynomial r x‖^6 * h x
  have hnorm (t : UnitAddCircle) : ‖fourier 1 t‖ = 1 := by simp [fourier_apply]
  have hlo (t : UnitAddCircle) : -(1:ℝ) ≤ (fourier 1 t).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (hnorm t))).1
  have ha : 0 < a := lt_of_lt_of_le (by norm_num : 0 < (3 : ℝ) + (-1)) (add_le_add_right (hlo (x 0)) 3)
  have hb : 0 < b := lt_of_lt_of_le (by norm_num : 0 < (3 : ℝ) + (-1))
    (add_le_add_right (hlo (graphMirror (argumentHalfGraph (oneGraphPolynomial r)) x 0)) 3)
  have hNZ : oneGraphPolynomial r x ≠ 0 := Complex.slitPlane_ne_zero
    (smallGraphPolynomial_slitPlane (by simpa [Complex.norm_real] using hr) x)
  have hs : 0 < s := mul_pos (pow_pos (norm_pos_iff.mpr hNZ) _) (hpos x)
  have hax : 0 < graphSliceAxial a b d :=
    add_pos_of_pos_of_nonneg (add_pos ha hb) (mul_nonneg hb.le (sq_nonneg _))
  have hsum : 0 < a+b+2 := by positivity
  have hM : fieldMatrix (literalGraphTensor r h) x = s • graphSliceMatrix a b d :=
    literalGraphTensor_matrices r h hh x
  refine ⟨(s*(a+b+2))⁻¹, inv_pos.mpr (mul_pos hs hsum), ?_⟩
  have hAsp : transverseSchurAspectSq (literalGraphTensor r h) x = graphSliceAspectSq a b d := by
    change (fieldMatrix (literalGraphTensor r h) x) 2 2 /
      ((fieldMatrix (literalGraphTensor r h) x) 1 1 -
        ((fieldMatrix (literalGraphTensor r h) x) 0 1)^2 /
          (fieldMatrix (literalGraphTensor r h) x) 0 0) = _
    rw [hM]
    change s * (a+b+2) / (s*(a+b)-(s*(b*d))^2/(s*graphSliceAxial a b d)) = _
    unfold graphSliceAspectSq graphSliceSchur
    field_simp [hs.ne', hax.ne']
  rw [hM, hAsp, graphSliceMatrix_inverse_angular _ _ _ _ ha hb hs]

end PeriodicAcoustic.Class97
