import PeriodicAcoustic.Class41WindingSlice

/-! The finite sum of physical winding shifts controls the compressed
layered matrix, with the coefficient-approximation errors added once. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Classical

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem windingSliceMultiplier_sandwich_norm_le (N : ℕ) (S : Finset (Fin 4 → ℤ))
    (a : (Fin 4 → ℤ) → ℂ) (j : ℤ) (P Q : CellL2 →L[ℂ] CellL2) {η : ℝ} (hη : 0 ≤ η)
    (hshift : ∀ n ∈ S, ‖P.comp ((characterL2Mul (windingTransverseIndex N n)).comp Q)‖ ≤ η) :
    ‖P.comp ((windingSliceMultiplier N S a j).comp Q)‖ ≤ η * ∑ n ∈ S, ‖a n‖ := by
  let R (n : Fin 4 → ℤ) := P.comp ((characterL2Mul (windingTransverseIndex N n)).comp Q)
  have hsum : P.comp ((windingSliceMultiplier N S a j).comp Q) =
      ∑ n ∈ S, if n 1 = j then a n • R n else 0 := by
    ext u : 1
    simp only [windingSliceMultiplier, ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    exact Finset.sum_congr rfl fun n _ => by
      split_ifs <;> simp only [R, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        zero_apply, map_zero]
  rw [hsum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  by_cases hj : n 1 = j
  · rw [ite_eq_left hj, norm_smul, mul_comm η]
    exact mul_le_mul_of_nonneg_left (hshift n hn) (norm_nonneg _)
  · rw [ite_eq_right hj, norm_zero]
    exact mul_nonneg hη (norm_nonneg _)

private theorem layeredWindingEntryMultiplier_sandwich_norm_le (M N : ℕ) (s : ℂ)
    (S T : Finset (Fin 4 → ℤ)) (a c : (Fin 4 → ℤ) → ℂ) (r m : ℤ)
    (P Q : CellL2 →L[ℂ] CellL2) {η : ℝ} (hη : 0 ≤ η)
    (hshiftS : ∀ n ∈ S, ‖P.comp ((characterL2Mul (windingTransverseIndex N n)).comp Q)‖ ≤ η)
    (hshiftT : ∀ n ∈ T, ‖P.comp ((characterL2Mul (windingTransverseIndex N n)).comp Q)‖ ≤ η) :
    ‖P.comp ((layeredWindingEntryMultiplier M N s S T a c r m).comp Q)‖ ≤
      ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ *
        (η * ∑ n ∈ S, ‖a n‖) + η * ∑ n ∈ T, ‖c n‖ := by
  let p := class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m
  rw [layeredWindingEntryMultiplier]
  by_cases ho : IsOmittedAxialPair M r m
  · rw [ite_eq_left ho, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (windingSliceMultiplier_sandwich_norm_le N S a (r-m) P Q hη hshiftS) (norm_nonneg p)
    · exact windingSliceMultiplier_sandwich_norm_le N T c (r-m) P Q hη hshiftT
  · rw [ite_eq_right ho, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, norm_zero]
    exact add_nonneg (mul_nonneg (norm_nonneg p) (mul_nonneg hη (Finset.sum_nonneg
      fun _ _ => norm_nonneg _))) (mul_nonneg hη (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- The compression of a physical entry is bounded by its two
approximation errors and the sum of the individual shift bounds. -/
theorem layeredOmittedEntryMultiplier_sandwich_norm_le_of_winding (M N : ℕ) (s : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (S T : Finset (Fin 4 → ℤ)) (a c : (Fin 4 → ℤ) → ℂ) {εd εU : ℝ}
    (hapD : ∀ x : Cell,
      ‖(d x : ℂ) - ∑ n ∈ S, a n * mFourier (windingCharacterIndex N n) x‖ ≤ εd)
    (hapU : ∀ x : Cell,
      ‖(U x : ℂ) - ∑ n ∈ T, c n * mFourier (windingCharacterIndex N n) x‖ ≤ εU)
    (r m : ℤ) (P Q : CellL2 →L[ℂ] CellL2) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (hshiftS : ∀ n ∈ S, ‖P.comp ((characterL2Mul (windingTransverseIndex N n)).comp Q)‖ ≤ η)
    (hshiftT : ∀ n ∈ T, ‖P.comp ((characterL2Mul (windingTransverseIndex N n)).comp Q)‖ ≤ η) :
    ‖P.comp ((layeredOmittedEntryMultiplier M s d U hd hU r m).comp Q)‖ ≤
      ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ *
        (εd + η * ∑ n ∈ S, ‖a n‖) + (εU + η * ∑ n ∈ T, ‖c n‖) := by
  let K := P.comp ((layeredOmittedEntryMultiplier M s d U hd hU r m).comp Q)
  let K' := P.comp ((layeredWindingEntryMultiplier M N s S T a c r m).comp Q)
  calc
    ‖K‖ = ‖(K - K') + K'‖ := by rw [sub_add_cancel]
    _ ≤ ‖K - K'‖ + ‖K'‖ := norm_add_le _ _
    _ ≤ (‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ * εd + εU) +
        (‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ *
          (η * ∑ n ∈ S, ‖a n‖) + η * ∑ n ∈ T, ‖c n‖) :=
      add_le_add
        (layeredOmittedEntryMultiplier_comp_approx_of_winding M N s d U hd hU S T a c hapD hapU r m P Q hP hQ)
        (layeredWindingEntryMultiplier_sandwich_norm_le M N s S T a c r m P Q hη hshiftS hshiftT)
    _ = _ := by ring

/-- Summing the retained entries bounds the complete finite physical
crossing in the padded axial trace. -/
theorem finiteOmittedAxialMatrix_layeredShell_norm_le_of_winding (M N : ℕ)
    (rows : Finset ℤ) (s : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (S T : Finset (Fin 4 → ℤ)) (a c : (Fin 4 → ℤ) → ℂ) {εd εU : ℝ}
    (hapD : ∀ x : Cell,
      ‖(d x : ℂ) - ∑ n ∈ S, a n * mFourier (windingCharacterIndex N n) x‖ ≤ εd)
    (hapU : ∀ x : Cell,
      ‖(U x : ℂ) - ∑ n ∈ T, c n * mFourier (windingCharacterIndex N n) x‖ ≤ εU)
    (Q : ℤ → CellL2 →L[ℂ] CellL2)
    (hQadj : ∀ r ∈ rows, (Q r).adjoint = Q r)
    (hQaxial : ∀ r ∈ rows, ∀ f, axialL2Projection 0 (Q r f) = Q r f)
    (hQnorm : ∀ r ∈ rows, ‖Q r‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (hshift : ∀ r ∈ rows, ∀ m ∈ rows, ∀ n ∈ S ∪ T,
      ‖(Q r).comp ((characterL2Mul (windingTransverseIndex N n)).comp (Q m))‖ ≤ η) :
    let χ := finitePaddedShellProjection rows Q
    let K := finiteOmittedAxialMatrix M rows
      (class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
    ‖χ.comp (K.comp χ)‖ ≤ ∑ r ∈ rows, ∑ m ∈ rows,
      (‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ *
        (εd + η * ∑ n ∈ S, ‖a n‖) + (εU + η * ∑ n ∈ T, ‖c n‖)) := by
  refine (finiteOmittedAxialMatrix_layeredShell_norm_le M rows s d U hd hU Q hQadj hQaxial).trans ?_
  exact Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun m hm =>
    layeredOmittedEntryMultiplier_sandwich_norm_le_of_winding M N s d U hd hU S T a c
      hapD hapU r m (Q r) (Q m) (hQnorm r hr) (hQnorm m hm) hη
      (fun n hn => hshift r hr m hm n (Finset.mem_union_left _ hn))
      (fun n hn => hshift r hr m hm n (Finset.mem_union_right _ hn))

end PeriodicAcoustic.Class41