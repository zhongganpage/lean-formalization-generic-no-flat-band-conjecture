import PeriodicAcoustic.Class63LiftExteriorInverse

/-! Uniform exterior inverses on every finite enlargement of a literal
Class 63 disk, using the same bound as for the full lift. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

private def scalarTransverseMask (S : Finset TransverseIndex) :
    TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ :=
  transverseBlockShift 0 (fun m => if m ∈ S then 1 else 0) 1 fun m => by
    by_cases hm : m ∈ S
    · rw [ite_eq_left hm]
      change ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    · simp [hm]

def liftedTransverseMask (S : Finset TransverseIndex) : LiftTransverseRows →L[ℂ] LiftTransverseRows :=
  blockRowOperator fun r s => if s = r then scalarTransverseMask S else 0

theorem liftedTransverseMask_apply (S : Finset TransverseIndex)
    (u : LiftTransverseRows) (r : LiftRow) (m : TransverseIndex) :
    liftedTransverseMask S u r m = if m ∈ S then u r m else 0 := by
  rw [liftedTransverseMask,blockRowOperator_apply]
  simp only [lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single r]
  · simp only [ite_true,scalarTransverseMask,transverseBlockShift_apply,sub_zero]
    by_cases hm : m ∈ S <;> simp [hm]
  · intro s _ hs
    simp [hs]
  · simp

theorem norm_liftedTransverseMask_le_one (S : Finset TransverseIndex) : ‖liftedTransverseMask S‖ ≤ 1 := by
  unfold liftedTransverseMask
  apply norm_blockRowOperator_le _ (fun (r s : LiftRow) => if s = r then 1 else 0) zero_le_one
  · intro r s
    split
    · exact transverseBlockShift_opNorm_le _ _ _ _
    · simp
  · intro r
    simp
  · intro s
    simp

/-- Extend the inverse on the finite exterior by zero. The asserted
rows are the original lift rows tested on its finite support. -/
theorem exists_liftTruncatedExteriorInverse (i : Fin 7) (e : ℝ)
    (he : e ≤ ((windowRow i).upper : ℝ)) (S : Finset TransverseIndex) :
    ∃ N : LiftTransverseRows →L[ℂ] LiftTransverseRows,
      ‖N‖ ≤ ((windowRow i).exteriorInverseBound : ℝ) ∧
      (∀ f r m, m ∉ S ∨ m ∈ transverseDisk (windowRow i) → N f r m = 0) ∧
      (∀ f r m, m ∈ S → m ∉ transverseDisk (windowRow i) →
        ((e-transverseEnergy (windowRow i) m : ℝ) : ℂ)*N f (exchangeLiftCopies r) m+
          liftPotentialOperator (N f) r m = f r m) := by
  let F := (liftedTransverseMask S).comp (freeLiftExteriorInverse i e he)
  have hF : ‖F‖ ≤ (panelExteriorDetuning i)⁻¹ := by
    refine ((liftedTransverseMask S).opNorm_comp_le _).trans ?_
    simpa only [one_mul] using mul_le_mul (norm_liftedTransverseMask_le_one S)
      (freeLiftExteriorInverse_norm i e he) (norm_nonneg _) zero_le_one
  obtain ⟨N,hN,hEq,_⟩ := exists_exterior_inverse_of_detuning F
    liftPotentialOperator hF liftPotentialOperator_norm_lt_fifteen.le (panelExteriorDetuning_gt_fifteen i)
  refine ⟨N,?_ ,?_,?_⟩
  · simpa only [WindowRow.exteriorInverseBound,panelExteriorDetuning,Rat.cast_inv,Rat.cast_sub,Rat.cast_ofNat]
      using hN
  · intro f r m hm
    have h := congrArg (fun v : LiftTransverseRows => v r m) (hEq f)
    change N f r m = liftedTransverseMask S
      (freeLiftExteriorInverse i e he (f-liftPotentialOperator (N f))) r m at h
    rcases hm with hm | hm
    · simpa only [liftedTransverseMask_apply,ite_eq_right hm] using h
    · by_cases hs : m ∈ S
      · simpa only [liftedTransverseMask_apply,ite_eq_left hs,freeLiftExteriorInverse_apply,inverseDetuning,
          ite_eq_left hm,zero_mul] using h
      · simpa only [liftedTransverseMask_apply,ite_eq_right hs] using h
  · intro f r m hm hDisk
    have h := congrArg (fun v : LiftTransverseRows => v (exchangeLiftCopies r) m) (hEq f)
    change N f (exchangeLiftCopies r) m = liftedTransverseMask S
      (freeLiftExteriorInverse i e he (f-liftPotentialOperator (N f))) (exchangeLiftCopies r) m at h
    simp only [liftedTransverseMask_apply,ite_eq_left hm,freeLiftExteriorInverse_apply,inverseDetuning,
      ite_eq_right hDisk,exchangeLiftCopies_twice,Complex.ofReal_inv,PiLp.sub_apply,lp.coeFn_sub,
      Pi.sub_apply] at h
    have hNonzero : ((e-transverseEnergy (windowRow i) m : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have hd := transverseDisk_exterior_detuning i m hDisk he
      have hp := panelExteriorDetuning_gt_fifteen i
      intro hz
      rw [abs_sub_comm,hz,abs_zero] at hd
      change panelExteriorDetuning i ≤ 0 at hd
      linarith only [hp,hd]
    rw [h,← mul_assoc,mul_inv_cancel₀ hNonzero,one_mul,sub_add_cancel]

end PeriodicAcoustic.Class63
