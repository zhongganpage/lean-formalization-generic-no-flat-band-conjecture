import PeriodicAcoustic.Class59AxialForce

/-! The reflected 4-by-6 bound B for the axial forcing operator. -/

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class59

noncomputable section

private theorem momentumSqQ_nonneg (j : ℕ) : 0 ≤ momentumSqQ j := by
  unfold momentumSqQ
  positivity

theorem reflectedMomentum_norm {N : ℕ} (j : Fin N) (s : Bool) :
    ‖normalizedAxialMomentum (reflectedRow j s)‖ = Real.sqrt (momentumSqQ j.val : ℝ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Complex.sq_norm, Real.sq_sqrt (by exact_mod_cast momentumSqQ_nonneg j.val)]
  cases s <;>
    norm_num [reflectedRow, normalizedAxialMomentum, theta, momentumSqQ, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem reflectedRow_diff_abs (i : Fin 4) (j : Fin 6) (s t : Bool) :
    (reflectedRow i s - reflectedRow j t).natAbs =
      if s = t then i.val - j.val + (j.val - i.val) else i.val+j.val+1 := by
  cases s <;> cases t <;> simp [reflectedRow] <;> omega

private def forceEntryCap (i : Fin 4) (j : Fin 6) (s t : Bool) : ℝ :=
  (axialHarmonicQ (reflectedRow i s - reflectedRow j t).natAbs : ℝ) *
    Real.sqrt ((momentumSqQ i.val : ℝ) * (momentumSqQ j.val : ℝ))

private theorem forceEntryCap_nonneg (i : Fin 4) (j : Fin 6) (s t : Bool) :
    0 ≤ forceEntryCap i j s t := by
  apply mul_nonneg _ (Real.sqrt_nonneg _)
  have h (r : ℕ) : 0 ≤ axialHarmonicQ r := by unfold axialHarmonicQ; split_ifs <;> norm_num
  exact_mod_cast h _

private theorem forceEntryCap_row (i : Fin 4) (j : Fin 6) (s : Bool) :
    (∑ t, forceEntryCap i j s t) ≤ (B i j : ℝ) := by
  have h := axialPair_bound i j
  unfold forceEntryCap
  simp only [Fintype.sum_bool, reflectedRow_diff_abs]
  cases s <;> simp [axialPairCoefficientQ, Rat.cast_add] at h ⊢ <;> nlinarith only [h]

private theorem forceEntryCap_col (i : Fin 4) (j : Fin 6) (t : Bool) :
    (∑ s, forceEntryCap i j s t) ≤ (B i j : ℝ) := by
  have h := axialPair_bound i j
  unfold forceEntryCap
  simp only [Fintype.sum_bool, reflectedRow_diff_abs]
  cases t <;> simp [axialPairCoefficientQ, Rat.cast_add] at h ⊢ <;> nlinarith only [h]

private theorem axialInputForce_reflected_norm_le (f : CellL2)
    (i : Fin 4) (j : Fin 6) (s t : Bool) :
    ‖axialInputForce (reflectedRow i s) (reflectedRow j t) f‖ ≤
      forceEntryCap i j s t * ‖transverseCoordinate (j,t) (extendedPhysicalFourier f)‖ := by
  refine (axialInputForce_norm_le _ _ _).trans_eq ?_
  rw [reflectedMomentum_norm, reflectedMomentum_norm, extendedPhysicalFourier_coordinate]
  unfold forceEntryCap
  rw [← Real.sqrt_mul (by exact_mod_cast momentumSqQ_nonneg i.val)]
  ring

/-- The physical axial force of the retained rows is bounded by the
literal matrix B acting on the six physical reflected-pair norms. -/
theorem retainedAxialForce_pair_norm_le (f : CellL2) (i : Fin 4) :
    ‖transversePair i (retainedAxialForce f)‖ ≤ pairRowBound (axialPairNorm f) i := by
  have hCoord (i : Fin 4) (s : Bool) : ‖transverseCoordinate (i,s) (retainedAxialForce f)‖ ≤
      ∑ j : Fin 6, ∑ t : Bool, forceEntryCap i j s t *
        ‖transverseCoordinate (j,t) (extendedPhysicalFourier f)‖ := by
    rw [retainedAxialForce_coordinate]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
      axialInputForce_reflected_norm_le f i j s t)
  have h := transversePair_of_coordinate_bounds (extendedPhysicalFourier f) (retainedAxialForce f)
    forceEntryCap (fun i j => (B i j : ℝ)) forceEntryCap_nonneg forceEntryCap_row
    forceEntryCap_col hCoord i
  simp only [extendedPhysicalFourier_pair_norm] at h
  exact h

end
end PeriodicAcoustic.Class59
