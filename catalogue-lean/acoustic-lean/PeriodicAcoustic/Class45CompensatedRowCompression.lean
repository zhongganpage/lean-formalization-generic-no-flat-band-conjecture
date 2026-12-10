import PeriodicAcoustic.Class45CompensatedWindingSlice

/-! Sum the physical compensated row envelopes after shell compression,
using the two per-row approximation errors once. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Classical

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class39 Class41 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem compensatedSliceMultiplier_sandwich_norm_le (N M : ℕ) (k : ℤ) (S : Finset (TransverseFastIndex))
    (a : (TransverseFastIndex) → ℂ) (j : ℤ) (P Q : CellL2 →L[ℂ] CellL2) {η : ℝ} (hη : 0 ≤ η)
    (hshift : ∀ n ∈ S, ‖P.comp ((characterL2Mul (compensatedTransverseIndex N M k n)).comp Q)‖ ≤ η) :
    ‖P.comp ((compensatedSliceMultiplier N M k S a j).comp Q)‖ ≤ η * ∑ n ∈ S, ‖a n‖ := by
  let R (n : TransverseFastIndex) := P.comp ((characterL2Mul (compensatedTransverseIndex N M k n)).comp Q)
  have hsum : P.comp ((compensatedSliceMultiplier N M k S a j).comp Q) =
      ∑ n ∈ S, if n (Sum.inr 0) = j then a n • R n else 0 := by
    ext u : 1
    simp only [compensatedSliceMultiplier, ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    exact Finset.sum_congr rfl fun n _ => by
      split_ifs <;> simp only [R, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        zero_apply, map_zero]
  rw [hsum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  by_cases hj : n (Sum.inr 0) = j
  · rw [ite_eq_left hj, norm_smul, mul_comm η]
    exact mul_le_mul_of_nonneg_left (hshift n hn) (norm_nonneg _)
  · rw [ite_eq_right hj, norm_zero]
    exact mul_nonneg hη (norm_nonneg _)

private theorem layeredCompensatedEntryMultiplier_sandwich_norm_le (cut N M : ℕ) (k : ℤ) (s : ℂ)
    (S T : Finset (TransverseFastIndex)) (a c : (TransverseFastIndex) → ℂ) (r m : ℤ)
    (P Q : CellL2 →L[ℂ] CellL2) {η : ℝ} (hη : 0 ≤ η)
    (hshiftS : ∀ n ∈ S, ‖P.comp ((characterL2Mul (compensatedTransverseIndex N M k n)).comp Q)‖ ≤ η)
    (hshiftT : ∀ n ∈ T, ‖P.comp ((characterL2Mul (compensatedTransverseIndex N M k n)).comp Q)‖ ≤ η) :
    ‖P.comp ((layeredCompensatedEntryMultiplier cut N M k s S T a c r m).comp Q)‖ ≤
      ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ *
        (η * ∑ n ∈ S, ‖a n‖) + η * ∑ n ∈ T, ‖c n‖ := by
  let p := class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m
  rw [layeredCompensatedEntryMultiplier]
  by_cases ho : IsOmittedAxialPair cut r m
  · rw [ite_eq_left ho, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (compensatedSliceMultiplier_sandwich_norm_le N M k S a (r-m) P Q hη hshiftS) (norm_nonneg p)
    · exact compensatedSliceMultiplier_sandwich_norm_le N M k T c (r-m) P Q hη hshiftT
  · rw [ite_eq_right ho, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, norm_zero]
    exact add_nonneg (mul_nonneg (norm_nonneg p) (mul_nonneg hη (Finset.sum_nonneg
      fun _ _ => norm_nonneg _))) (mul_nonneg hη (Finset.sum_nonneg fun _ _ => norm_nonneg _))

private theorem comp_sandwich_sub_le_of_contracts
    (A B P Q : CellL2 →L[ℂ] CellL2) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    {ε : ℝ} (h : ‖A-B‖ ≤ ε) :
    ‖P.comp (A.comp Q)-P.comp (B.comp Q)‖ ≤ ε := by
  rw [← ContinuousLinearMap.comp_sub,← ContinuousLinearMap.sub_comp]
  calc
    _ ≤ ‖P‖*‖(A-B).comp Q‖ := P.opNorm_comp_le _
    _ ≤ ‖(A-B).comp Q‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ ≤ ‖A-B‖*‖Q‖ := (A-B).opNorm_comp_le Q
    _ ≤ ‖A-B‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ (norm_nonneg (A-B))
    _ ≤ _ := h

/-- The compression of a physical entry is bounded by its two
approximation errors and the sum of the individual shift bounds. -/
theorem layeredOmittedEntryMultiplier_sandwich_norm_le_of_compensatedWinding (cut N M : ℕ) (k : ℤ) (s : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (S T : Finset (TransverseFastIndex)) (a c : (TransverseFastIndex) → ℂ) {εd εU : ℝ}
    (hApprox : ∀ (r m : ℤ),
      ‖layeredOmittedEntryMultiplier cut s d U hd hU r m -
          layeredCompensatedEntryMultiplier cut N M k s S T a c r m‖ ≤
        ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ * εd + εU)
    (r m : ℤ) (P Q : CellL2 →L[ℂ] CellL2) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (hshiftS : ∀ n ∈ S, ‖P.comp ((characterL2Mul (compensatedTransverseIndex N M k n)).comp Q)‖ ≤ η)
    (hshiftT : ∀ n ∈ T, ‖P.comp ((characterL2Mul (compensatedTransverseIndex N M k n)).comp Q)‖ ≤ η) :
    ‖P.comp ((layeredOmittedEntryMultiplier cut s d U hd hU r m).comp Q)‖ ≤
      ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ *
        (εd + η * ∑ n ∈ S, ‖a n‖) + (εU + η * ∑ n ∈ T, ‖c n‖) := by
  let K := P.comp ((layeredOmittedEntryMultiplier cut s d U hd hU r m).comp Q)
  let K' := P.comp ((layeredCompensatedEntryMultiplier cut N M k s S T a c r m).comp Q)
  calc
    ‖K‖ = ‖(K - K') + K'‖ := by rw [sub_add_cancel]
    _ ≤ ‖K - K'‖ + ‖K'‖ := norm_add_le _ _
    _ ≤ (‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ * εd + εU) +
        (‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ *
          (η * ∑ n ∈ S, ‖a n‖) + η * ∑ n ∈ T, ‖c n‖) :=
      add_le_add
        (comp_sandwich_sub_le_of_contracts _ _ P Q hP hQ (hApprox r m))
        (layeredCompensatedEntryMultiplier_sandwich_norm_le cut N M k s S T a c r m P Q hη hshiftS hshiftT)
    _ = _ := by ring

/-- Summing the retained entries bounds the complete finite physical
crossing in the padded axial trace. -/
theorem finiteOmittedAxialMatrix_layeredShell_norm_le_of_compensatedWinding (cut N M : ℕ) (k : ℤ)
    (rows : Finset ℤ) (s : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (S T : Finset (TransverseFastIndex)) (a c : (TransverseFastIndex) → ℂ) {εd εU : ℝ}
    (hApprox : ∀ (r m : ℤ),
      ‖layeredOmittedEntryMultiplier cut s d U hd hU r m -
          layeredCompensatedEntryMultiplier cut N M k s S T a c r m‖ ≤
        ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ * εd + εU)
    (Q : ℤ → CellL2 →L[ℂ] CellL2)
    (hQadj : ∀ r ∈ rows, (Q r).adjoint = Q r)
    (hQaxial : ∀ r ∈ rows, ∀ f, axialL2Projection 0 (Q r f) = Q r f)
    (hQnorm : ∀ r ∈ rows, ‖Q r‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (hshift : ∀ r ∈ rows, ∀ m ∈ rows, ∀ n ∈ S ∪ T,
      ‖(Q r).comp ((characterL2Mul (compensatedTransverseIndex N M k n)).comp (Q m))‖ ≤ η) :
    let χ := finitePaddedShellProjection rows Q
    let K := finiteOmittedAxialMatrix cut rows
      (class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
    ‖χ.comp (K.comp χ)‖ ≤ ∑ r ∈ rows, ∑ m ∈ rows,
      (‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ *
        (εd + η * ∑ n ∈ S, ‖a n‖) + (εU + η * ∑ n ∈ T, ‖c n‖)) := by
  refine (finiteOmittedAxialMatrix_layeredShell_norm_le cut rows s d U hd hU Q hQadj hQaxial).trans ?_
  exact Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun m hm =>
    layeredOmittedEntryMultiplier_sandwich_norm_le_of_compensatedWinding cut N M k s d U hd hU S T a c
      hApprox r m (Q r) (Q m) (hQnorm r hr) (hQnorm m hm) hη
      (fun n hn => hshift r hr m hm n (Finset.mem_union_left _ hn))
      (fun n hn => hshift r hr m hm n (Finset.mem_union_right _ hn))

end PeriodicAcoustic.Class45
