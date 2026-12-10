import PeriodicAcoustic.ScalarLimits
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The source tilt thresholds use the original integer shift length.
Their total budget is finite over all stages and lattice shifts. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class20

def tiltEuclideanShiftLength (g : Index) : ℝ :=
  Real.sqrt (∑ i, (g i : ℝ)^2)

def tiltStageShiftWeight (p : ℕ × Index) : ℝ :=
  (((p.1 : ℝ)+1)^2)⁻¹ * (tiltEuclideanShiftLength p.2 ^ 4)⁻¹

theorem tiltStageShiftWeight_nonneg (p : ℕ × Index) : 0 ≤ tiltStageShiftWeight p := by
  unfold tiltStageShiftWeight
  positivity

private theorem norm_castFourierIndex_le_tiltEuclideanShiftLength (g : Index) :
    ‖fun i => (g i : ℝ)‖ ≤ tiltEuclideanShiftLength g := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg (g j : ℝ))).mpr
    (by rw [sq_abs]; exact Finset.single_le_sum (fun j _ => sq_nonneg (g j : ℝ)) (Finset.mem_univ i))

private theorem castFourierIndex_ne_zero {g : Index} (hg : g ≠ 0) :
    (fun i => (g i : ℝ)) ≠ 0 := by
  intro h
  apply hg
  funext i
  have hi : (g i : ℝ) = 0 := congrFun h i
  exact_mod_cast hi

theorem summable_tiltStageShiftWeight : Summable tiltStageShiftWeight := by
  have hTime : Summable (fun j : ℕ => (((j : ℝ)+1)^2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  have hShift : Summable (fun g : Index => (tiltEuclideanShiftLength g ^ 4)⁻¹) := by
    refine (fourierIndex_summable_real_norm_inv_pow 4 (by decide)).of_nonneg_of_le (fun g => by positivity) ?_
    intro g
    by_cases hg : g = 0
    · subst g
      simp [tiltEuclideanShiftLength]
    · rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (inv_anti₀ (norm_pos_iff.mpr (castFourierIndex_ne_zero hg))
          (norm_castFourierIndex_le_tiltEuclideanShiftLength g)) 4
  exact hTime.mul_of_nonneg hShift (fun _ => inv_nonneg.mpr (sq_nonneg _))
    (fun _ => inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _))

theorem tiltStageShiftWeight_pos (j : ℕ) {g : Index} (hg : g ≠ 0) :
    0 < tiltStageShiftWeight (j,g) := by
  have hL : 0 < tiltEuclideanShiftLength g :=
    (norm_pos_iff.mpr (castFourierIndex_ne_zero hg)).trans_le
      (norm_castFourierIndex_le_tiltEuclideanShiftLength g)
  unfold tiltStageShiftWeight
  dsimp only
  positivity

theorem tiltStageShiftWeight_zero (j : ℕ) : tiltStageShiftWeight (j,0) = 0 := by
  simp [tiltStageShiftWeight,tiltEuclideanShiftLength]

theorem exists_tiltThreshold_tsum_lt (M K : ℝ) (hM : 0 < M) (hK : 0 ≤ K) :
    ∃ γ > 0, (∑' p : ℕ × Index, ENNReal.ofReal (K*γ*tiltStageShiftWeight p)) < ENNReal.ofReal M := by
  let W := ∑' p, tiltStageShiftWeight p
  have hW : 0 ≤ W := tsum_nonneg tiltStageShiftWeight_nonneg
  let D := 1+K*W
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hK hW)
  let γ := M/(2*D)
  have hγ : 0 < γ := div_pos hM (mul_pos (by norm_num) hD)
  refine ⟨γ,hγ,?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun p => mul_nonneg (mul_nonneg hK hγ.le) (tiltStageShiftWeight_nonneg p))
    (summable_tiltStageShiftWeight.mul_left (K*γ)),tsum_mul_left]
  apply (ENNReal.ofReal_lt_ofReal_iff hM).mpr
  change K*γ*W < M
  have hKW : K*W ≤ D := by dsimp only [D]; linarith
  have hγD : γ*D = M/2 := by dsimp only [γ]; field_simp [hD.ne']
  calc
    K*γ*W = γ*(K*W) := by ring
    _ ≤ γ*D := mul_le_mul_of_nonneg_left hKW hγ.le
    _ = M/2 := hγD
    _ < _ := half_lt_self hM

end PeriodicAcoustic.Class20
