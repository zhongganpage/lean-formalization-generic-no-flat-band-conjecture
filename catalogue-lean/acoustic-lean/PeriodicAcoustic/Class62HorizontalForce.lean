import PeriodicAcoustic.Class65HorizontalForce

/-! The two exact Class 62 strip bounds on the actual normalized kernel,
with the millionths force grid used by the signed row certificates. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class62

open Class49.AnalyticStrip Class59 Class65

def horizontalForceBound (f : CellL2) (n r : ℤ) : ℝ :=
  ∑ l : Fin 5, ∑ q : Fin 3,
    let a := (l.val : ℤ)-2
    let v := (q.val : ℤ)-1
    (forceEntryMillion n (n-a) v : ℝ)/1000000 * ‖horizontalFourierRow f (n-a) (r-v)‖

theorem pointSeven_forceMillion_eq (n m q : ℤ) :
    DetuningRegime.pointSeven.forceMillion n m q = forceEntryMillion n m q := rfl

theorem horizontalForceBound_nonneg (f : CellL2) (n r : ℤ) : 0 ≤ horizontalForceBound f n r := by
  unfold horizontalForceBound
  positivity

theorem horizontalForce_norm_le_bound (f : CellL2) (n r : ℤ) :
    ‖DetuningRegime.pointSeven.horizontalForce f n r‖ ≤ horizontalForceBound f n r := by
  simpa only [DetuningRegime.horizontalForceGridBound, horizontalForceBound, pointSeven_forceMillion_eq] using
    DetuningRegime.pointSeven.horizontalForce_norm_le_gridBound f n r

theorem horizontalRowEquation_of_kernel (β e : ℝ) (u : formGraph 0)
    (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ) :
    RowEquation β e r (horizontalFourierRow (formGraphValue 0 u) n r)
      (-DetuningRegime.pointSeven.horizontalForce (formGraphValue 0 u) n r) := by
  apply DetuningRegime.pointSeven.horizontalRowEquation_of_kernel β e u _ n r
  rwa [DetuningRegime.normalizedPencil_pointSeven]

theorem horizontalRow_gap_mul_norm_le_bound {e A B β : ℝ}
    (hβ : HorizontalSquaresAvoid e A B β) (u : formGraph 0)
    (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ)
    (hd : 0 < min (B+(r : ℝ)^2) (A-(r : ℝ)^2)) :
    min (B+(r : ℝ)^2) (A-(r : ℝ)^2) * ‖horizontalFourierRow (formGraphValue 0 u) n r‖ ≤
      horizontalForceBound (formGraphValue 0 u) n r := by
  let b := min (B+(r : ℝ)^2) (A-(r : ℝ)^2)
  let f := formGraphValue 0 u
  let U := horizontalFourierRow f n r
  let F := DetuningRegime.pointSeven.horizontalForce f n r
  have hEq : RowEquation β e r U (-F) := horizontalRowEquation_of_kernel β e u hu n r
  have hpt (m : ℤ) : ‖((b : ℂ) • U : Horizontal) m‖ ≤ ‖(-F) m‖ := by
    rw [← hEq m, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right (free_verticalRow_gap_of_horizontalSquaresAvoid hβ m r)
      (norm_nonneg _)
  have h := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) hpt
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at h
  rw [abs_of_pos (show 0 < b from hd)] at h
  exact h.trans (horizontalForce_norm_le_bound f n r)

theorem horizontalRow_norm_le_bound_div_gap {e A B β : ℝ}
    (hβ : HorizontalSquaresAvoid e A B β) (u : formGraph 0)
    (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ)
    (hd : 0 < min (B+(r : ℝ)^2) (A-(r : ℝ)^2)) :
    ‖horizontalFourierRow (formGraphValue 0 u) n r‖ ≤ horizontalForceBound (formGraphValue 0 u) n r /
      min (B+(r : ℝ)^2) (A-(r : ℝ)^2) := by
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm]
  exact horizontalRow_gap_mul_norm_le_bound hβ u hu n r hd

theorem preliminary_horizontalRow_norm_le {e β : ℝ}
    (hβ : HorizontalSquaresAvoid e 368 12 β) (u : formGraph 0)
    (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ) (hr : |r| ≤ 19) :
    ‖horizontalFourierRow (formGraphValue 0 u) n r‖ ≤ horizontalForceBound (formGraphValue 0 u) n r /
      min (12+(r : ℝ)^2) (368-(r : ℝ)^2) :=
  horizontalRow_norm_le_bound_div_gap hβ u hu n r (preliminary_verticalRow_margin_pos r hr)

theorem sharpened_horizontalRow_norm_le {e β : ℝ}
    (hβ : HorizontalSquaresAvoid e 293 12 β) (u : formGraph 0)
    (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ) (hr : |r| ≤ 17) :
    ‖horizontalFourierRow (formGraphValue 0 u) n r‖ ≤ horizontalForceBound (formGraphValue 0 u) n r /
      min (12+(r : ℝ)^2) (293-(r : ℝ)^2) :=
  horizontalRow_norm_le_bound_div_gap hβ u hu n r (sharpened_verticalRow_margin_pos r hr)

end PeriodicAcoustic.Class62

