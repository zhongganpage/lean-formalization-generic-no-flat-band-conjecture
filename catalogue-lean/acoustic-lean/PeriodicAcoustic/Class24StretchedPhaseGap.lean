import PeriodicAcoustic.Class24PhaseGap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Specialization of real phase selection to the physical stretched
lattice after the constant drift shear. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators Matrix ENNReal

namespace PeriodicAcoustic.Class24

private def stretchedTiltedMatrix (h : ℝ) (d : Phase) (β : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![h*d 0, h*β 0*d 1, h*β 1*d 2;
     0, h*d 1, 0;
     0, 0, h*d 2]

def stretchedTiltedMomentum (h : ℝ) (d : Phase) (β : Fin 2 → ℝ) : Phase →ₗ[ℝ] Phase :=
  Matrix.toLin' (stretchedTiltedMatrix h d β)

theorem stretchedTiltedMomentum_apply (h : ℝ) (d : Phase) (β : Fin 2 → ℝ) (v : Phase) :
    stretchedTiltedMomentum h d β v =
      ![h*(d 0*v 0 + ∑ j : Fin 2, β j * (d j.succ * v j.succ)),
        h*d 1*v 1, h*d 2*v 2] := by
  funext i
  fin_cases i
  all_goals simp [stretchedTiltedMomentum, stretchedTiltedMatrix, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

theorem stretchedTiltedMomentum_det (h : ℝ) (d : Phase) (β : Fin 2 → ℝ) :
    LinearMap.det (stretchedTiltedMomentum h d β) = h^3 * (d 0 * d 1 * d 2) := by
  rw [stretchedTiltedMomentum, LinearMap.det_toLin', Matrix.det_fin_three]
  simp [stretchedTiltedMatrix]
  ring

def stretchedPhaseGap (c h : ℝ) (d : Phase) : ℝ :=
  c * (h * Real.sqrt h * Real.sqrt (d 0 * d 1 * d 2))

theorem stretchedPhaseGap_eq_rpow (c h : ℝ) (d : Phase) (hh : 0 < h) :
    stretchedPhaseGap c h d = c * Real.sqrt (d 0 * d 1 * d 2) * h^(3/2 : ℝ) := by
  have he : h * Real.sqrt h = h^(3/2 : ℝ) := by
    calc
      _ = h^(1 : ℝ) * h^(1/2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = _ := by rw [← Real.rpow_add hh]; norm_num
  unfold stretchedPhaseGap
  rw [he]
  ring

/-- The final sublevel-volume argument gives the source gap
`c sqrt(det D) h^(3/2)` even with arbitrary constant drift. -/
theorem exists_stretchedTiltedPhaseGap (C : ℝ) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (h : ℝ) (_ : 0 < h) (d : Phase) (_ : ∀ i, 0 < d i) (β : Fin 2 → ℝ)
        (F : Phase → ℂ) (_ : Measurable F),
        volume {z | ‖F z‖ < stretchedPhaseGap c h d} ≤ ENNReal.ofReal (C * (stretchedPhaseGap c h d)^2) →
          ∃ r ∈ phaseBox (2*Real.pi), ∀ n : Index,
            stretchedPhaseGap c h d ≤
              ‖F (stretchedTiltedMomentum h d β (r + latticeShift (2*Real.pi) n))‖ := by
  obtain ⟨c,hc,hex⟩ := exists_phase_gap_of_quadratic_sublevel (2*Real.pi) C (by positivity) hC
  refine ⟨c,hc,fun h hh d hd β F hF hV => ?_⟩
  let L := stretchedTiltedMomentum h d β
  have hL : 0 < LinearMap.det L := by
    rw [stretchedTiltedMomentum_det h d β]
    exact mul_pos (pow_pos hh _) (mul_pos (mul_pos (hd 0) (hd 1)) (hd 2))
  have he : c * Real.sqrt (LinearMap.det L) = stretchedPhaseGap c h d := by
    rw [sqrt_scaled_det L h (d 0 * d 1 * d 2) hh.le (stretchedTiltedMomentum_det h d β)]
    rfl
  have h := hex L hL F hF (he.symm ▸ hV)
  rw [he] at h
  exact h

end PeriodicAcoustic.Class24
