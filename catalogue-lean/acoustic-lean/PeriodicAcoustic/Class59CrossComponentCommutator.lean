import PeriodicAcoustic.Class59CrossComponentWeights

/-! Exact cross-component commutator on the maximal free transverse domain. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def crossComponentForward (β : TransversePhase) (e : ℝ) (i : Fin 5) (A : V →L[ℂ] V) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  transverseBlockShift (resonantShift i) (crossComponentBlock β e i A)
    ‖A‖ (crossComponentBlock_norm_le β e i A)

def crossComponentCorrectionForward (β : TransversePhase) (e : ℝ) (i : Fin 5)
    (A : V →L[ℂ] V) : TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  transverseBlockShift (resonantShift i) (crossComponentDividedBlock β e i A)
    (‖A‖/(detuningThreshold i : ℝ)) (crossComponentDividedBlock_norm_le β e i A)

variable [CompleteSpace V]

/-- The exact high-high part whose entries are between distinct components. -/
def crossComponentOperator (β : TransversePhase) (e : ℝ) (A : Fin 5 → V →L[ℂ] V) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  ∑ i, (crossComponentForward β e i (A i) + star (crossComponentForward β e i (A i)))

/-- The bounded correction with the signed exact energy denominator. -/
def crossComponentCorrection (β : TransversePhase) (e : ℝ) (A : Fin 5 → V →L[ℂ] V) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  ∑ i, (crossComponentCorrectionForward β e i (A i) -
    star (crossComponentCorrectionForward β e i (A i)))

theorem crossComponentCorrection_skew (β : TransversePhase) (e : ℝ) (A : Fin 5 → V →L[ℂ] V) :
    (crossComponentCorrection β e A).adjoint = -crossComponentCorrection β e A := by
  change star (crossComponentCorrection β e A) = _
  unfold crossComponentCorrection
  rw [star_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_sub,star_star,neg_sub]

theorem crossComponentCorrection_norm_le (β : TransversePhase) (e : ℝ)
    (A : Fin 5 → V →L[ℂ] V) :
    ‖crossComponentCorrection β e A‖ ≤ ∑ i, 2*(‖A i‖/(detuningThreshold i : ℝ)) := by
  unfold crossComponentCorrection
  refine (norm_sum_le Finset.univ (fun i : Fin 5 =>
    crossComponentCorrectionForward β e i (A i) -
      star (crossComponentCorrectionForward β e i (A i)))).trans ?_
  apply Finset.sum_le_sum
  intro i _
  let S := crossComponentCorrectionForward β e i (A i)
  change ‖S-star S‖ ≤ _
  calc
    _ ≤ ‖S‖ + ‖star S‖ := norm_sub_le S (star S)
    _ = 2*‖S‖ := by
      change ‖S‖ + ‖S.adjoint‖ = _
      rw [LinearIsometryEquiv.norm_map,two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (transverseBlockShift_opNorm_le _ _ _ _) (by norm_num)

omit [CompleteSpace V] in
private theorem apply_detuning_factor (a b : ℂ) (K B : V →L[ℂ] V)
    (h : (a-b) • K = B) (x : V) : a • K x = K (b • x)+B x := by
  have hx : (a-b) • K x = B x := congrArg (fun K : V →L[ℂ] V => K x) h
  rw [sub_smul] at hx
  rw [map_smul,← hx]
  abel

private theorem cross_pair_kinetic_coeff (β : TransversePhase) (e : ℝ) (i : Fin 5)
    (A : V →L[ℂ] V) (u : TransverseBlockL2 V) (hu : transverseBlockFreeDomain β u)
    (m : TransverseMode) :
    (freeTransverseEnergy β m : ℂ) •
      ((crossComponentCorrectionForward β e i A - star (crossComponentCorrectionForward β e i A)) u) m =
      ((crossComponentCorrectionForward β e i A - star (crossComponentCorrectionForward β e i A))
        (transverseBlockFreeApply β u hu)) m +
      ((crossComponentForward β e i A + star (crossComponentForward β e i A)) u) m := by
  let q := resonantShift i
  let K := crossComponentDividedBlock β e i A
  let B := crossComponentBlock β e i A
  have h1 := componentDetuning_smul_divided β e i A m
  change ((freeTransverseEnergy β m - freeTransverseEnergy β (m-q) : ℝ) : ℂ) • K m = B m at h1
  rw [Complex.ofReal_sub] at h1
  have hK := congrArg star (componentDetuning_smul_divided β e i A (m+q))
  simp only [star_smul,Complex.star_def,Complex.conj_ofReal,
    ContinuousLinearMap.star_eq_adjoint] at hK
  change ((freeTransverseEnergy β (m+q) - freeTransverseEnergy β ((m+q)-q) : ℝ) : ℂ) •
    (K (m+q)).adjoint = (B (m+q)).adjoint at hK
  rw [add_sub_cancel_right,Complex.ofReal_sub] at hK
  have h2 : ((freeTransverseEnergy β m : ℂ)-(freeTransverseEnergy β (m+q) : ℂ)) •
      (K (m+q)).adjoint = -(B (m+q)).adjoint := by
    rw [← neg_sub,neg_smul,hK]
  have hForward := apply_detuning_factor _ _ _ _ h1 (u (m-q))
  have hBackward := apply_detuning_factor _ _ _ _ h2 (u (m+q))
  simp only [crossComponentCorrectionForward,crossComponentForward,sub_apply,add_apply,
    lp.coeFn_sub,lp.coeFn_add,Pi.sub_apply,Pi.add_apply,ContinuousLinearMap.star_eq_adjoint,
    transverseBlockShift_apply,transverseBlockShift_adjoint_apply,transverseBlockFreeApply_coeff,smul_sub]
  change (freeTransverseEnergy β m : ℂ) • K m (u (m-q)) -
    (freeTransverseEnergy β m : ℂ) • (K (m+q)).adjoint (u (m+q)) = _
  rw [hForward,hBackward]
  simp only [neg_apply]
  abel

theorem crossComponent_kinetic_coeff (β : TransversePhase) (e : ℝ)
    (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V)
    (hu : transverseBlockFreeDomain β u) (m : TransverseMode) :
    (freeTransverseEnergy β m : ℂ) • (crossComponentCorrection β e A u) m =
      (crossComponentCorrection β e A (transverseBlockFreeApply β u hu)) m +
        (crossComponentOperator β e A u) m := by
  simp only [crossComponentCorrection,crossComponentOperator,sum_apply,
    lp.coeFn_sum,Finset.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => cross_pair_kinetic_coeff β e i (A i) u hu m)

theorem crossComponentCorrection_freeDomain (β : TransversePhase) (e : ℝ)
    (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V)
    (hu : transverseBlockFreeDomain β u) :
    transverseBlockFreeDomain β (crossComponentCorrection β e A u) :=
  transverseBlockFreeDomain_of_coeff β _ _ u hu (crossComponent_kinetic_coeff β e A u hu)

/-- The commutator is exact on the full domain of the free operator. -/
theorem crossComponent_graph_commutator (β : TransversePhase) (e : ℝ)
    (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V)
    (hu : transverseBlockFreeDomain β u) :
    transverseBlockFreeApply β (crossComponentCorrection β e A u)
        (crossComponentCorrection_freeDomain β e A u hu) -
      crossComponentCorrection β e A (transverseBlockFreeApply β u hu) =
        crossComponentOperator β e A u :=
  transverseBlockFree_commutator_of_coeff β _ _ u hu (crossComponent_kinetic_coeff β e A u hu)

theorem crossComponent_commutator_pairing (β : TransversePhase) (e : ℝ)
    (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V)
    (hu : transverseBlockFreeDomain β u) :
    (⟪crossComponentOperator β e A u,u⟫_ℂ).re =
      2*(⟪crossComponentCorrection β e A u,
        transverseBlockFreeApply β u hu-(e : ℂ) • u⟫_ℂ).re :=
  transverseBlockFree_commutator_pairing β e _ _ (crossComponentCorrection_skew β e A)
    u hu (crossComponent_kinetic_coeff β e A u hu)

theorem crossComponentOperator_apply (β : TransversePhase) (e : ℝ)
    (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V) (m : TransverseMode) :
    crossComponentOperator β e A u m =
      ∑ i, (crossComponentBlock β e i (A i) m (u (m-resonantShift i)) +
        (crossComponentBlock β e i (A i) (m+resonantShift i)).adjoint (u (m+resonantShift i))) := by
  simp only [crossComponentOperator,sum_apply,lp.coeFn_sum,Finset.sum_apply,
    add_apply,lp.coeFn_add,Pi.add_apply,ContinuousLinearMap.star_eq_adjoint,crossComponentForward,
    transverseBlockShift_apply,transverseBlockShift_adjoint_apply]

theorem abs_crossComponent_commutator_pairing_le (β : TransversePhase) (e : ℝ)
    (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V)
    (hu : transverseBlockFreeDomain β u) :
    |(⟪crossComponentOperator β e A u,u⟫_ℂ).re| ≤
      2*‖crossComponentCorrection β e A u‖ *
        ‖transverseBlockFreeApply β u hu-(e : ℂ) • u‖ := by
  rw [crossComponent_commutator_pairing β e A u hu,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2:ℝ))
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

end PeriodicAcoustic.Class59
