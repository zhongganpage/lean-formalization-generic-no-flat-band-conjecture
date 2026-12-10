import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The capped exponential distance weight changes a Fourier
coefficient by at most the exponential cost of its shift. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

variable {Γ : Type*} [PseudoMetricSpace Γ]

/-- Bounded approximation to the exponential weight of the distance
to the characteristic support. -/
def cappedDistanceWeight (S : Set Γ) (w cap : ℝ) (n : Γ) : ℝ :=
  Real.exp (w*min (infDist n S) cap)

theorem cappedDistanceWeight_pos (S : Set Γ) (w cap : ℝ) (n : Γ) :
    0 < cappedDistanceWeight S w cap n := Real.exp_pos _

theorem cappedDistanceWeight_eq_one {S : Set Γ} {w cap : ℝ} (hCap : 0 ≤ cap)
    {n : Γ} (hn : n ∈ S) : cappedDistanceWeight S w cap n = 1 := by
  simp only [cappedDistanceWeight,infDist_zero_of_mem hn,min_eq_left hCap,mul_zero,Real.exp_zero]

theorem cappedDistanceWeight_eq_of_le {S : Set Γ} {w cap : ℝ} {n : Γ}
    (hCap : infDist n S ≤ cap) :
    cappedDistanceWeight S w cap n = Real.exp (w*infDist n S) := by
  rw [cappedDistanceWeight,min_eq_left hCap]

private theorem min_infDist_sub_le (S : Set Γ) (cap : ℝ) (n m : Γ) :
    min (infDist n S) cap-min (infDist m S) cap ≤ dist n m := by
  by_cases h : infDist m S ≤ cap
  · rw [min_eq_left h,sub_le_iff_le_add']
    exact (min_le_left _ _).trans (infDist_le_infDist_add_dist (x := n) (y := m) (s := S))
  · rw [min_eq_right (le_of_not_ge h)]
    exact (sub_nonpos.mpr (min_le_right _ _)).trans dist_nonneg

/-- The ratio controlling every coefficient of the conjugated
matrix has a bound independent of the cap. -/
theorem cappedDistanceWeight_div_le (S : Set Γ) {w : ℝ} (hw : 0 ≤ w)
    (cap : ℝ) (n m : Γ) :
    cappedDistanceWeight S w cap n/cappedDistanceWeight S w cap m ≤ Real.exp (w*dist n m) := by
  rw [cappedDistanceWeight,cappedDistanceWeight,← Real.exp_sub,Real.exp_le_exp,← mul_sub]
  exact mul_le_mul_of_nonneg_left (min_infDist_sub_le S cap n m) hw

/-- The weighted array retains its shift bound with the indicated
exponential loss. This inequality holds at every finite cap. -/
theorem norm_weightedFourierEntry_le (S : Set Γ) {w : ℝ} (hw : 0 ≤ w)
    (cap : ℝ) (n m : Γ) (entry : ℂ) :
    ‖((cappedDistanceWeight S w cap n/cappedDistanceWeight S w cap m : ℝ) : ℂ)*entry‖ ≤
      Real.exp (w*dist n m)*‖entry‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
    (div_pos (cappedDistanceWeight_pos S w cap n) (cappedDistanceWeight_pos S w cap m))]
  exact mul_le_mul_of_nonneg_right (cappedDistanceWeight_div_le S hw cap n m) (norm_nonneg _)

end PeriodicAcoustic.Class20
