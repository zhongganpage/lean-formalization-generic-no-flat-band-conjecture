import PeriodicAcoustic.Class63LiftPotentialNorm
import PeriodicAcoustic.Class63ExteriorNeumann

/-! Exact bounded exterior inverse of the eight-row Fourier lift on each source panel. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

def exchangeLiftCopies (i : LiftRow) : LiftRow := (!i.1,i.2)

@[simp] theorem exchangeLiftCopies_twice (i : LiftRow) : exchangeLiftCopies (exchangeLiftCopies i) = i := by
  rcases i with ⟨s,i⟩
  cases s <;> rfl

def panelExteriorDetuning (i : Fin 7) : ℝ := (windowRow i).next-(windowRow i).upper

theorem panelExteriorDetuning_gt_fifteen (i : Fin 7) : (15 : ℝ) < panelExteriorDetuning i := by
  unfold panelExteriorDetuning
  have h : ((windowRow i).upper : ℝ)+15 < ((windowRow i).next : ℝ) := by
    exact_mod_cast (windowRow_numeric i).2.1
  linarith only [h]

def inverseDetuning (i : Fin 7) (e : ℝ) (m : TransverseIndex) : ℂ :=
  if m ∈ transverseDisk (windowRow i) then 0 else ((((e-transverseEnergy (windowRow i) m)⁻¹) : ℝ) : ℂ)

private theorem inverseDetuning_norm (i : Fin 7) {e : ℝ} (he : e ≤ ((windowRow i).upper : ℝ))
    (m : TransverseIndex) : ‖inverseDetuning i e m‖ ≤ (panelExteriorDetuning i)⁻¹ := by
  have hΔ : 0 < panelExteriorDetuning i := (by norm_num : (0:ℝ)<15).trans (panelExteriorDetuning_gt_fifteen i)
  by_cases hm : m ∈ transverseDisk (windowRow i)
  · simp [inverseDetuning,hm,hΔ.le]
  · rw [inverseDetuning,ite_eq_right hm,Complex.norm_real,Real.norm_eq_abs,abs_inv,
      abs_sub_comm]
    exact inv_anti₀ hΔ (transverseDisk_exterior_detuning i m hm he)

private def scalarExteriorInverse (i : Fin 7) (e : ℝ) (he : e ≤ ((windowRow i).upper : ℝ)) :
    TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ :=
  transverseBlockShift 0 (fun m => inverseDetuning i e m • (1 : ℂ →L[ℂ] ℂ))
    (panelExteriorDetuning i)⁻¹ fun m => by
      rw [norm_smul]
      calc
        _ ≤ ‖inverseDetuning i e m‖*1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact inverseDetuning_norm i he m

def freeLiftExteriorInverse (i : Fin 7) (e : ℝ) (he : e ≤ ((windowRow i).upper : ℝ)) :
    LiftTransverseRows →L[ℂ] LiftTransverseRows :=
  blockRowOperator fun r s => if s = exchangeLiftCopies r then scalarExteriorInverse i e he else 0

theorem freeLiftExteriorInverse_apply (i : Fin 7) (e : ℝ) (he : e ≤ ((windowRow i).upper : ℝ))
    (f : LiftTransverseRows) (r : LiftRow) (m : TransverseIndex) :
    freeLiftExteriorInverse i e he f r m = inverseDetuning i e m*f (exchangeLiftCopies r) m := by
  rw [freeLiftExteriorInverse,blockRowOperator_apply]
  simp only [lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single (exchangeLiftCopies r)]
  · simp only [ite_true,scalarExteriorInverse,transverseBlockShift_apply,
      sub_zero,smul_apply,one_apply_eq_self,smul_eq_mul]
  · intro s _ hs
    simp [hs]
  · simp

theorem freeLiftExteriorInverse_norm (i : Fin 7) (e : ℝ) (he : e ≤ ((windowRow i).upper : ℝ)) :
    ‖freeLiftExteriorInverse i e he‖ ≤ (panelExteriorDetuning i)⁻¹ := by
  have hΔ : 0 ≤ (panelExteriorDetuning i)⁻¹ := inv_nonneg.mpr
    ((by norm_num : (0:ℝ)≤15).trans (panelExteriorDetuning_gt_fifteen i).le)
  unfold freeLiftExteriorInverse
  apply norm_blockRowOperator_le _ (fun r s => if s = exchangeLiftCopies r then (panelExteriorDetuning i)⁻¹ else 0) hΔ
  · intro r s
    split
    · exact transverseBlockShift_opNorm_le _ _ _ _
    · simp
  · intro r
    simp
  · intro s
    have h (r : LiftRow) : s = exchangeLiftCopies r ↔ r = exchangeLiftCopies s := by
      constructor <;> intro h <;> simpa using (congrArg exchangeLiftCopies h).symm
    simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true,le_rfl]

/-- Each literal exterior has a bounded inverse in the sense of its full
Fourier equations on omitted transverse modes. -/
theorem exists_liftExteriorInverse (i : Fin 7) (e : ℝ) (he : e ≤ ((windowRow i).upper : ℝ)) :
    ∃ N : LiftTransverseRows →L[ℂ] LiftTransverseRows,
      ‖N‖ ≤ ((windowRow i).exteriorInverseBound : ℝ) ∧
      (∀ f r m, m ∈ transverseDisk (windowRow i) → N f r m = 0) ∧
      (∀ f r m, m ∉ transverseDisk (windowRow i) →
        ((e-transverseEnergy (windowRow i) m : ℝ) : ℂ)*N f (exchangeLiftCopies r) m+
          liftPotentialOperator (N f) r m = f r m) := by
  obtain ⟨N,hN,hEq,_⟩ := exists_exterior_inverse_of_detuning (freeLiftExteriorInverse i e he)
    liftPotentialOperator (freeLiftExteriorInverse_norm i e he)
    liftPotentialOperator_norm_lt_fifteen.le (panelExteriorDetuning_gt_fifteen i)
  refine ⟨N,?_,?_,?_⟩
  · simpa only [WindowRow.exteriorInverseBound,panelExteriorDetuning,Rat.cast_inv,Rat.cast_sub,Rat.cast_ofNat] using hN
  · intro f r m hm
    have h := congrArg (fun v : LiftTransverseRows => v r m) (hEq f)
    change N f r m = freeLiftExteriorInverse i e he (f-liftPotentialOperator (N f)) r m at h
    simpa only [freeLiftExteriorInverse_apply,inverseDetuning,ite_eq_left hm,zero_mul] using h
  · intro f r m hm
    have h := congrArg (fun v : LiftTransverseRows => v (exchangeLiftCopies r) m) (hEq f)
    change N f (exchangeLiftCopies r) m =
      freeLiftExteriorInverse i e he (f-liftPotentialOperator (N f)) (exchangeLiftCopies r) m at h
    simp only [freeLiftExteriorInverse_apply,inverseDetuning,ite_eq_right hm,exchangeLiftCopies_twice,
      Complex.ofReal_inv,PiLp.sub_apply,lp.coeFn_sub,Pi.sub_apply] at h
    have hNonzero : ((e-transverseEnergy (windowRow i) m : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have hd := transverseDisk_exterior_detuning i m hm he
      have hp := panelExteriorDetuning_gt_fifteen i
      intro hz
      rw [abs_sub_comm, hz, abs_zero] at hd
      change panelExteriorDetuning i ≤ 0 at hd
      linarith only [hp,hd]
    rw [h,← mul_assoc,mul_inv_cancel₀ hNonzero,one_mul,sub_add_cancel]

end PeriodicAcoustic.Class63
