import PeriodicAcoustic.Class71OpticalSliceNormStability

/-! The norm of the two-row optical commutator inherits the
axial derivative stability of its individual rows. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class71

open Class43

attribute [local instance] circleHaarMeasureSpace

theorem opticalSliceRowsOperator_sub_eq
    (a q b r : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ) (y : TransverseCell)
    (ha : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
    (hb : ∀ j, Summable (opticalAxialSliceCommEnvelope (b j) (r j)))
    (hc : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j-b j) (q j-r j))) :
    opticalSliceRowsOperator (fun j => a j-b j) (fun j => q j-r j) H hc y =
      opticalSliceRowsOperator a q H ha y-opticalSliceRowsOperator b r H hb y := by
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro i
  rw [sub_apply,PiLp.sub_apply,opticalSliceRowsOperator_apply,
    opticalSliceRowsOperator_apply,opticalSliceRowsOperator_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [opticalAxialSliceCommOperator_sub_eq (a j) (q j) (b j) (r j) y (ha j) (hb j) (hc j),
    sub_apply,smul_sub]

theorem opticalPointwiseSliceNorm_abs_sub_le_envelopes
    (a q b r : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (ha : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
    (hb : ∀ j, Summable (opticalAxialSliceCommEnvelope (b j) (r j)))
    (hc : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j-b j) (q j-r j)))
    (U : Fin 2 → Fin 2 → ℝ) (y : TransverseCell) (hH : ∀ i j, |H y i j| ≤ U i j) :
    |opticalPointwiseSliceNorm a q H ha y-opticalPointwiseSliceNorm b r H hb y| ≤
      Real.sqrt (∑ i, (∑ j, U i j*(∑' k, opticalAxialSliceCommEnvelope (a j-b j) (q j-r j) k))^2) := by
  unfold opticalPointwiseSliceNorm
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← opticalSliceRowsOperator_sub_eq a q b r H y ha hb hc]
  exact opticalPointwiseSliceNorm_le_envelopes _ _ H hc U y hH

theorem exists_opticalPointwiseSliceNorm_derivative_stability :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (a q b r : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ),
      ∀ (ha : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
        (hb : ∀ j, Summable (opticalAxialSliceCommEnvelope (b j) (r j))),
      (∀ j, SmoothPeriodicScalar (fun x => ((a j-b j : C(Cell,ℝ)) x:ℂ))) →
      (∀ j, SmoothPeriodicScalar (fun x => ((q j-r j : C(Cell,ℝ)) x:ℂ))) →
      ∀ D M : ℝ, 0 ≤ D → 0 ≤ M →
      (∀ j x, |(a j-b j : C(Cell,ℝ)) x| ≤ D ∧
        |((realCoordinateDeriv 0)^[4]) (a j-b j : C(Cell,ℝ)) x| ≤ D ∧
        |(q j-r j : C(Cell,ℝ)) x| ≤ D ∧
        |((realCoordinateDeriv 0)^[4]) (q j-r j : C(Cell,ℝ)) x| ≤ D) →
      (∀ y i j, |H y i j| ≤ M) →
      ∀ y, |opticalPointwiseSliceNorm a q H ha y-opticalPointwiseSliceNorm b r H hb y| ≤
        Real.sqrt 2 * (2 * M * L * D) := by
  obtain ⟨L,hL,hB⟩ := exists_opticalAxialSliceCommEnvelope_derivative_budget
  refine ⟨L,hL,?_⟩
  intro a q b r H ha hb hab hqr D M hD hM hDcap hMcap y
  let E (j : Fin 2) := opticalAxialSliceCommEnvelope (a j-b j) (q j-r j)
  have hE (j : Fin 2) : Summable (E j) ∧ (∑' k, E j k) ≤ L*D :=
    hB _ _ (hab j) (hqr j) D hD (hDcap j)
  have hBound := opticalPointwiseSliceNorm_abs_sub_le_envelopes a q b r H ha hb
    (fun j => (hE j).1) (fun _ _ => M) y (hMcap y)
  apply hBound.trans
  rw [← Real.sqrt_sq (show 0 ≤ 2*M*L*D by positivity),← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  have hS : M*(∑' k, E 0 k)+M*(∑' k, E 1 k) ≤ 2*M*L*D := by
    calc
      _ ≤ M*(L*D)+M*(L*D) := add_le_add
        (mul_le_mul_of_nonneg_left (hE 0).2 hM) (mul_le_mul_of_nonneg_left (hE 1).2 hM)
      _ = _ := by ring
  have hS0 : 0 ≤ M*(∑' k, E 0 k)+M*(∑' k, E 1 k) := by
    apply add_nonneg <;> exact mul_nonneg hM (tsum_nonneg (opticalAxialSliceCommEnvelope_nonneg _ _))
  have hh := pow_le_pow_left₀ hS0 hS 2
  change (M*(∑' k, E 0 k)+M*(∑' k, E 1 k))^2+
    (M*(∑' k, E 0 k)+M*(∑' k, E 1 k))^2 ≤ 2*(2*M*L*D)^2
  linarith only [hh]

end PeriodicAcoustic.Class71
