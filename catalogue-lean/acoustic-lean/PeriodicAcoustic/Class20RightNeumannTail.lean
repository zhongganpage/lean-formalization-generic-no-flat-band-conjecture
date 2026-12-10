import PeriodicAcoustic.Class20ExactStageResidual
import PeriodicAcoustic.Class20RightNeumannPolynomial

/-! The omitted Neumann terms in a right normalization are controlled
by their geometric tail in the actual operator norm. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class20

variable {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]

omit [CompleteSpace A] in
private theorem summable_norm_neumann_terms (T : A) (hT : ‖T‖ < 1) :
    Summable (fun j : ℕ => ‖(-T)^j‖) := by
  refine (summable_geometric_of_lt_one (norm_nonneg T) hT).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro j
  simpa only [norm_neg] using norm_pow_le (-T) j

omit [CompleteSpace A] in
theorem norm_stageRightInverse_le (T : A) (hT : ‖T‖ < 1) :
    ‖stageRightInverse T‖ ≤ 1/(1-‖T‖) := by
  have hs := summable_norm_neumann_terms T hT
  have hGeom := summable_geometric_of_lt_one (norm_nonneg T) hT
  unfold stageRightInverse
  calc
    _ ≤ ∑' j : ℕ, ‖(-T)^j‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j : ℕ, ‖T‖^j := hs.tsum_le_tsum (fun j => by simpa only [norm_neg] using norm_pow_le (-T) j) hGeom
    _ = _ := by rw [tsum_geometric_of_lt_one (norm_nonneg T) hT,one_div]

set_option maxHeartbeats 800000 in
theorem norm_stageRightInverse_sub_polynomial_le
    (T : A) (hT : ‖T‖ < 1) (N : ℕ) :
    ‖stageRightInverse T-rightNeumannPolynomial T N‖ ≤ ‖T‖^(N+1)/(1-‖T‖) := by
  let f (j : ℕ) := (-T)^j
  have hAbs := summable_norm_neumann_terms T hT
  have hS : Summable f := hAbs.of_norm
  have hTailAbs : Summable (fun j => ‖f (j+(N+1))‖) := (summable_nat_add_iff (N+1)).mpr hAbs
  have hGeom : Summable (fun j : ℕ => ‖T‖^(j+(N+1))) :=
    (summable_nat_add_iff (N+1)).mpr (summable_geometric_of_lt_one (norm_nonneg T) hT)
  have he : stageRightInverse T-rightNeumannPolynomial T N = ∑' j : ℕ, f (j+(N+1)) := by
    change (∑' j : ℕ, f j)-(∑ j ∈ Finset.range (N+1), f j) = _
    exact sub_eq_iff_eq_add.mpr ((hS.sum_add_tsum_nat_add (N+1)).symm.trans (add_comm _ _))
  rw [he]
  calc
    _ ≤ ∑' j, ‖f (j+(N+1))‖ := norm_tsum_le_tsum_norm hTailAbs
    _ ≤ ∑' j : ℕ, ‖T‖^(j+(N+1)) :=
      hTailAbs.tsum_le_tsum (fun j => by simpa only [f,norm_neg] using norm_pow_le (-T) (j+(N+1))) hGeom
    _ = (∑' j : ℕ, ‖T‖^j)*‖T‖^(N+1) := by
      simpa only [pow_add] using
        (summable_geometric_of_lt_one (norm_nonneg T) hT).tsum_mul_right (‖T‖^(N+1))
    _ = _ := by rw [tsum_geometric_of_lt_one (norm_nonneg T) hT]; ring

omit [CompleteSpace A] in
theorem norm_stageRightInverse_le_two (T : A) (hT : ‖T‖ ≤ 1/2) :
    ‖stageRightInverse T‖ ≤ 2 := by
  have hT' : ‖T‖ < 1 := hT.trans_lt (by norm_num)
  refine (norm_stageRightInverse_le T hT').trans ?_
  exact (div_le_iff₀ (sub_pos.mpr hT')).mpr (by linarith)

theorem norm_stageRightInverse_sub_polynomial_le_dyadic
    (T : A) (hT : ‖T‖ ≤ 1/2) (N : ℕ) :
    ‖stageRightInverse T-rightNeumannPolynomial T N‖ ≤ 2/(2 : ℝ)^(N+1) := by
  have hT' : ‖T‖ < 1 := hT.trans_lt (by norm_num)
  refine (norm_stageRightInverse_sub_polynomial_le T hT' N).trans ?_
  calc
    _ ≤ (1/2 : ℝ)^(N+1)/(1-‖T‖) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hT _) (sub_nonneg.mpr hT'.le)
    _ ≤ (1/2 : ℝ)^(N+1)/(1/2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = _ := by rw [div_pow,one_pow]; ring

end PeriodicAcoustic.Class20
