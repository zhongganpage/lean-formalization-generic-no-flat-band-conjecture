import PeriodicAcoustic.Class59ReflectedPairSchur
import PeriodicAcoustic.Class59CrossComponentCommutator
import PeriodicAcoustic.Class59PairErrorAssembly

/-! Pairwise estimates of the physical transverse Fourier errors. The
literal material caps, the kinetic residual cap, and the lower bound on
the low compression are explicit inputs. -/

noncomputable section

open scoped BigOperators InnerProductSpace Matrix ComplexConjugate

namespace PeriodicAcoustic.Class59

abbrev RetainedBlocks := ReflectedBlocks (Fin 4)
abbrev RetainedFiber := ReflectedFiber (Fin 4)

/-- The directional entry-cap inputs for the literal material matrix. -/
def MaterialPairCaps (A : Fin 5 → RetainedFiber →L[ℂ] RetainedFiber) : Prop :=
  ∀ q, ReflectedPairCap (A q) (fun i j => (J q i j : ℝ))

private theorem J_symmetric (q : Fin 5) (i j : Fin 4) : J q i j = J q j i := by
  fin_cases q <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem crossPair_rowForm (q : Fin 5) (z : Fin 6 → ℝ) :
    crossPair q z = ∑ i : Fin 4, z (i.castAdd 2) * ∑ j : Fin 4, (J q i j : ℝ) * pairRowBound z j :=
  rfl

private theorem crossPair_rowForm_swapped (q : Fin 5) (z : Fin 6 → ℝ) :
    crossPair q z = ∑ i : Fin 4, (∑ j : Fin 4, (J q i j : ℝ) * z (j.castAdd 2)) *
      pairRowBound z i := by
  rw [crossPair_rowForm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [J_symmetric q j i]
    ring

private theorem pairHop_inner_le (q : Fin 5) (A : RetainedFiber →L[ℂ] RetainedFiber)
    (hA : ReflectedPairCap A (fun i j => (J q i j : ℝ)))
    (b c : TransverseMode → ℂ) (ρ : ℝ) (hb : ∀ m, ‖b m‖ ≤ ρ) (hc : ∀ m, ‖c m‖ ≤ ρ)
    (u v w : RetainedBlocks)
    (hv : ∀ m, v m = b m • A (u (m-resonantShift q)) + c m • A.adjoint (u (m+resonantShift q)))
    (x y : Fin 4 → ℝ) (hx : ∀ i, ‖transversePair i u‖ ≤ x i) (hy : ∀ i, ‖transversePair i w‖ ≤ y i) :
    |(⟪v,w⟫_ℂ).re| ≤ ρ * ∑ i, (∑ j, (J q i j : ℝ) * x j) * y i := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hb 0)
  have hrow (i : Fin 4) : ‖transversePair i v‖ ≤ ρ * ∑ j, (J q i j : ℝ) * x j := by
    refine (transversePair_twoHop_le A (resonantShift q) b c ρ hb hc _ hA u v hv i).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx j) (mul_nonneg hρ (by exact_mod_cast J_nonnegative q i j))
  apply (transversePair_inner_abs_le v w).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul (hrow i) (hy i) (norm_nonneg _) ((norm_nonneg _).trans (hrow i))

private def dividedMask (β : TransversePhase) (e : ℝ) (q : Fin 5) (m : TransverseMode) : ℂ := by
  classical
  exact if crossComponent β e m (m - resonantShift q) then (componentDetuning β q m : ℂ)⁻¹ else 0

private theorem dividedMask_norm_le (β : TransversePhase) (e : ℝ) (q : Fin 5) (m : TransverseMode) :
    ‖dividedMask β e q m‖ ≤ (detuningThreshold q : ℝ)⁻¹ := by
  classical
  have ht : 0 < (detuningThreshold q : ℝ) := by exact_mod_cast detuningThreshold_pos q
  unfold dividedMask
  split
  · rename_i hm
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, ← one_div, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one ht (abs_componentDetuning_ge β e q m hm)
  · exact (by simp [inv_nonneg.mpr ht.le])

private theorem crossComponentDividedBlock_eq (β : TransversePhase) (e : ℝ) (q : Fin 5)
    (A : RetainedFiber →L[ℂ] RetainedFiber) (m : TransverseMode) :
    crossComponentDividedBlock β e q A m = dividedMask β e q m • A := by
  classical
  by_cases h : crossComponent β e m (m - resonantShift q)
  · simp [crossComponentDividedBlock, crossComponentBlock, dividedMask, h]
  · simp [crossComponentDividedBlock, crossComponentBlock, dividedMask, h]
    exact (zero_smul ℂ A).symm

private theorem correction_apply_as_twoHops (β : TransversePhase) (e : ℝ) (q : Fin 5)
    (A : RetainedFiber →L[ℂ] RetainedFiber) (u : RetainedBlocks) (m : TransverseMode) :
    ((crossComponentCorrectionForward β e q A - star (crossComponentCorrectionForward β e q A)) u) m =
      dividedMask β e q m • A (u (m-resonantShift q)) +
        (-star (dividedMask β e q (m+resonantShift q))) • A.adjoint (u (m+resonantShift q)) := by
  have hr := congrArg star (crossComponentDividedBlock_eq β e q A (m+resonantShift q))
  simp only [star_smul, ContinuousLinearMap.star_eq_adjoint] at hr
  simp only [crossComponentCorrectionForward, sub_apply, lp.coeFn_sub,
    Pi.sub_apply, ContinuousLinearMap.star_eq_adjoint, transverseBlockShift_apply,
    transverseBlockShift_adjoint_apply]
  rw [crossComponentDividedBlock_eq β e q A m, hr]
  simp only [smul_apply, neg_smul, sub_eq_add_neg]

theorem offComponentPairing_le (β : TransversePhase) (e : ℝ)
    (A : Fin 5 → RetainedFiber →L[ℂ] RetainedFiber) (hA : MaterialPairCaps A)
    (u : RetainedBlocks) (hu : transverseBlockFreeDomain β u) (z : Fin 6 → ℝ)
    (hz : ∀ i : Fin 4, ‖transversePair i u‖ ≤ z (i.castAdd 2))
    (hB : ∀ i : Fin 4,
      ‖transversePair i (transverseBlockFreeApply β u hu - (e : ℂ) • u)‖ ≤ pairRowBound z i) :
    |(⟪crossComponentOperator β e A u,u⟫_ℂ).re| ≤
      2 * ∑ q, crossPair q z / (detuningThreshold q : ℝ) := by
  let w := transverseBlockFreeApply β u hu - (e : ℂ) • u
  let v (q : Fin 5) := (crossComponentCorrectionForward β e q (A q) -
    star (crossComponentCorrectionForward β e q (A q))) u
  have hv (q : Fin 5) : |(⟪v q,w⟫_ℂ).re| ≤ crossPair q z / (detuningThreshold q : ℝ) := by
    rw [crossPair_rowForm_swapped, div_eq_mul_inv, mul_comm]
    exact pairHop_inner_le q (A q) (hA q) (dividedMask β e q)
      (fun m => -star (dividedMask β e q (m+resonantShift q))) _
      (dividedMask_norm_le β e q) (fun m => by simpa using dividedMask_norm_le β e q (m+resonantShift q))
      u (v q) w (correction_apply_as_twoHops β e q (A q) u) _ _ hz hB
  rw [crossComponent_commutator_pairing β e A u hu, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change |(⟪crossComponentCorrection β e A u,w⟫_ℂ).re| ≤ _
  have hs : crossComponentCorrection β e A u = ∑ q, v q := by
    simp only [crossComponentCorrection, sum_apply, v]
  rw [hs, sum_inner]
  change |Complex.reAddGroupHom (∑ q, ⟪v q,w⟫_ℂ)| ≤ _
  rw [map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hv q)

private theorem materialHop_apply (q : Fin 5) (A : RetainedFiber →L[ℂ] RetainedFiber)
    (u : RetainedBlocks) (m : TransverseMode) :
    ((transverseMaterialForward q A + star (transverseMaterialForward q A)) u) m =
      (1 : ℂ) • A (u (m-resonantShift q)) + (1 : ℂ) • A.adjoint (u (m+resonantShift q)) := by
  simp [transverseMaterialForward, ContinuousLinearMap.star_eq_adjoint, transverseBlockShift_adjoint_apply]

theorem highLowPairing_le (β : TransversePhase) (e : ℝ) (D : RetainedFiber →L[ℂ] RetainedFiber)
    (A : Fin 5 → RetainedFiber →L[ℂ] RetainedFiber) (hA : MaterialPairCaps A)
    (u : RetainedBlocks) (hu : transverseBlockFreeDomain β u) (z : Fin 6 → ℝ)
    (hz : ∀ i : Fin 4, ‖transversePair i u‖ ≤ z (i.castAdd 2))
    (hB : ∀ i : Fin 4,
      ‖transversePair i (transverseBlockFreeApply β u hu - (e : ℂ) • u)‖ ≤ pairRowBound z i) :
    2 * |(⟪transverseMaterialOperator D A (transverseBlockRestriction (lowTransverse β e) u),
      transverseBlockRestriction (highTransverse β e) u⟫_ℂ).re| ≤
      2 * ∑ q, crossPair q z / (diskWidth : ℝ) := by
  let v := transverseBlockRestriction (highTransverse β e) u
  let w := transverseBlockRestriction (lowTransverse β e) u
  have hD : 0 < (diskWidth : ℝ) := by exact_mod_cast diskWidth_pos
  have hv (i : Fin 4) : ‖transversePair i v‖ ≤ z (i.castAdd 2) := by
    rw [show v = transverseBlockRestriction (highTransverse β e) u from rfl, transversePair_restriction]
    exact (transverseRestriction_norm_le _ _).trans (hz i)
  have hw (i : Fin 4) : ‖transversePair i w‖ ≤ pairRowBound z i / (diskWidth : ℝ) :=
    (transversePair_low_norm_le β e i u hu).trans (div_le_div_of_nonneg_right (hB i) hD.le)
  let L (q : Fin 5) := (transverseMaterialForward q (A q) + star (transverseMaterialForward q (A q))) w
  have hp (q : Fin 5) : |(⟪L q,v⟫_ℂ).re| ≤ crossPair q z / (diskWidth : ℝ) := by
    have hh := pairHop_inner_le q (A q) (hA q) (fun _ => 1) (fun _ => 1) 1
      (fun _ => by norm_num) (fun _ => by norm_num)
      w (L q) v (materialHop_apply q (A q) w) _ _ hw hv
    rw [one_mul] at hh
    refine hh.trans_eq ?_
    rw [crossPair_rowForm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have he : (∑ j : Fin 4, (J q i j : ℝ) * (pairRowBound z j / (diskWidth : ℝ))) =
        (∑ j : Fin 4, (J q i j : ℝ) * pairRowBound z j) / (diskWidth : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
    rw [he]
    ring
  have hDiag : ⟪transverseDiagonalBlock D w,v⟫_ℂ = 0 :=
    transverseRestriction_inner_diagonal_compl (highTransverse β e) D u u
  have hdecomp : transverseMaterialOperator D A w = transverseDiagonalBlock D w + ∑ q, L q := by
    simp only [transverseMaterialOperator, add_apply, sum_apply, L]
  change 2 * |(⟪transverseMaterialOperator D A w,v⟫_ℂ).re| ≤ _
  rw [hdecomp, inner_add_left, hDiag, zero_add, sum_inner]
  change 2 * |Complex.reAddGroupHom (∑ q, ⟪L q,v⟫_ℂ)| ≤ _
  rw [map_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hp q)

def retainedGapForm (u : RetainedBlocks) : ℝ :=
  ∑ i : Fin 4, (gap (i.castAdd 2) : ℝ) * ‖transversePair i u‖ ^ 2

theorem retainedGapForm_split (β : TransversePhase) (e : ℝ) (u : RetainedBlocks) :
    retainedGapForm u = retainedGapForm (transverseBlockRestriction (highTransverse β e) u) +
      retainedGapForm (transverseBlockRestriction (lowTransverse β e) u) := by
  simp only [retainedGapForm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, transversePair_restriction, transversePair_restriction]
  congr 1
  exact (transverseRestriction_sq_add_compl (highTransverse β e) (transversePair i u)).symm

def lowNegativeAllowance (w : RetainedBlocks) : ℝ :=
  ∑ i : Fin 4, (nu i : ℝ) * ‖transversePair i w‖ ^ 2

theorem lowLowPairing_le (β : TransversePhase) (e : ℝ) (u : RetainedBlocks)
    (hu : transverseBlockFreeDomain β u) (z : Fin 6 → ℝ)
    (hB : ∀ i : Fin 4,
      ‖transversePair i (transverseBlockFreeApply β u hu - (e : ℂ) • u)‖ ≤ pairRowBound z i)
    {qLow : ℝ}
    (hLow : -lowNegativeAllowance (transverseBlockRestriction (lowTransverse β e) u) ≤ qLow) :
    retainedGapForm (transverseBlockRestriction (lowTransverse β e) u) - qLow ≤ lowDiskPairCost z := by
  let w := transverseBlockRestriction (lowTransverse β e) u
  have hD : 0 < (diskWidth : ℝ) := by exact_mod_cast diskWidth_pos
  have hw (i : Fin 4) : ‖transversePair i w‖ ≤ pairRowBound z i / (diskWidth : ℝ) :=
    (transversePair_low_norm_le β e i u hu).trans (div_le_div_of_nonneg_right (hB i) hD.le)
  calc
    _ ≤ retainedGapForm w + lowNegativeAllowance w := by linarith only [hLow]
    _ = ∑ i : Fin 4, (lowDiskWeight i : ℝ) * ‖transversePair i w‖ ^ 2 := by
      unfold retainedGapForm lowNegativeAllowance
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold lowDiskWeight
      push_cast
      change _ = ((gap (i.castAdd 2) : ℝ) + (nu i : ℝ)) * _
      ring
    _ ≤ ∑ i : Fin 4, (lowDiskWeight i : ℝ) * (pairRowBound z i / (diskWidth : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ∀ i, (0 : ℚ) ≤ lowDiskWeight i := by decide +kernel
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2) (by exact_mod_cast hi i)
    _ = lowDiskPairCost z := by
      simp only [lowDiskPairCost, div_pow, mul_div_assoc, Finset.sum_div]

end PeriodicAcoustic.Class59
