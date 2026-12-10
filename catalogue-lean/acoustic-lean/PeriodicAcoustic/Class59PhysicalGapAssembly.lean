import PeriodicAcoustic.Class59PhysicalRowErrors
import PeriodicAcoustic.Class59HighComponentLower

/-! Identification of the literal retained gap on the physical Fourier
block and assembly of the high and low compressions. -/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class59

/-- The four literal gap weights act diagonally on each reflected pair. -/
def retainedGapDiagonal : RetainedFiber →L[ℂ] RetainedFiber :=
  (show RetainedFiber →ₗ[ℂ] RetainedFiber from
    { toFun := fun u => WithLp.toLp 2 (fun r => (gap (r.1.castAdd 2) : ℂ) * u r)
      map_add' u v := by ext r; simp [mul_add]
      map_smul' a u := by ext r; simp [smul_eq_mul, mul_left_comm] }).toContinuousLinearMap

@[simp] theorem retainedGapDiagonal_apply (u : RetainedFiber) (r : Fin 4 × Bool) :
    retainedGapDiagonal u r = (gap (r.1.castAdd 2) : ℂ) * u r := rfl

theorem retainedGapDiagonal_fiber_pairing (v : RetainedFiber) :
    (⟪retainedGapDiagonal v,v⟫_ℂ).re =
      ∑ i : Fin 4, (gap (i.castAdd 2) : ℝ) * ‖pairProjection i v‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  change Complex.reAddGroupHom (∑ i : Fin 4, ∑ s : Bool,
    v (i,s) * star (retainedGapDiagonal v (i,s))) = _
  simp only [map_sum, EuclideanSpace.norm_sq_eq, pairProjection_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  rw [retainedGapDiagonal_apply]
  let c : ℝ := gap (i.castAdd 2)
  change (v (i,s) * star ((c : ℂ) * v (i,s))).re = c * ‖v (i,s)‖^2
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
  rw [mul_left_comm (v (i,s)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [Complex.mul_re, -Complex.ofReal_pow]

theorem retainedGapDiagonal_pairing (v : RetainedBlocks) :
    (⟪transverseDiagonalBlock retainedGapDiagonal v,v⟫_ℂ).re = retainedGapForm v := by
  have hi (i : Fin 4) : HasSum (fun m => (gap (i.castAdd 2) : ℝ) * ‖pairProjection i (v m)‖ ^ 2)
      ((gap (i.castAdd 2) : ℝ) * ‖transversePair i v‖ ^ 2) := by
    rw [transverseBlock_norm_sq]
    simpa only [transversePair_apply] using
      (transverseBlock_summable_sq (transversePair i v)).hasSum.mul_left (gap (i.castAdd 2) : ℝ)
  have hs : HasSum (fun m : TransverseMode => (⟪transverseDiagonalBlock retainedGapDiagonal v m,
        v m⟫_ℂ).re) (retainedGapForm v) := by
    unfold retainedGapForm
    apply (hasSum_sum (fun i _ => hi i)).congr_fun
    intro m
    rw [transverseDiagonalBlock_apply, retainedGapDiagonal_fiber_pairing]
  exact (Complex.reCLM.hasSum (lp.hasSum_inner _ _)).unique hs

private theorem restriction_inner_transfer (P : TransverseMode → Prop) (v w : RetainedBlocks) :
    ⟪transverseBlockRestriction P v,w⟫_ℂ = ⟪v,transverseBlockRestriction P w⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  by_cases hm : P m
  · rw [transverseBlockRestriction_of_mem _ _ hm, transverseBlockRestriction_of_mem _ _ hm]
  · rw [transverseBlockRestriction_of_not_mem _ _ hm, transverseBlockRestriction_of_not_mem _ _ hm,
      inner_zero_left, inner_zero_right]

theorem transverseMaterialOperator_selfAdjoint (D : RetainedFiber →L[ℂ] RetainedFiber)
    (hD : D.adjoint = D) (A : Fin 5 → RetainedFiber →L[ℂ] RetainedFiber) :
    (transverseMaterialOperator D A).adjoint = transverseMaterialOperator D A := by
  have hDiag : star (transverseDiagonalBlock D) = transverseDiagonalBlock D := by
    ext u m
    rw [ContinuousLinearMap.star_eq_adjoint, transverseDiagonalBlock,
      transverseBlockShift_adjoint_apply]
    simp [hD]
  change star (transverseMaterialOperator D A) = _
  unfold transverseMaterialOperator
  rw [star_add, star_sum, hDiag]
  congr 1
  exact Finset.sum_congr rfl fun q _ => by rw [star_add, star_star, add_comm]

/-- The three physical Fourier error estimates give the full retained
material lower bound, assuming the literal line/mean comparison and the
verified lower estimate on the low compression. -/
theorem retainedMaterial_pairing_ge (β : TransversePhase) (e : ℝ)
    (he : (comparisonCutoff : ℝ) ≤ e)
    (D : RetainedFiber →L[ℂ] RetainedFiber) (hD : D.adjoint = D)
    (A : Fin 5 → RetainedFiber →L[ℂ] RetainedFiber) (hA : MaterialPairCaps A)
    (hMean : ∀ v, retainedGapForm v ≤ (⟪transverseDiagonalBlock D v,v⟫_ℂ).re)
    (hLine : ∀ q v, retainedGapForm v ≤ (⟪transverseLineOperator q D A v,v⟫_ℂ).re)
    (u : RetainedBlocks) (hu : transverseBlockFreeDomain β u) (z : Fin 6 → ℝ)
    (hz : ∀ i : Fin 4, ‖transversePair i u‖ ≤ z (i.castAdd 2))
    (hB : ∀ i : Fin 4,
      ‖transversePair i (transverseBlockFreeApply β u hu - (e : ℂ) • u)‖ ≤ pairRowBound z i)
    (hLow : ∀ w, -lowNegativeAllowance w ≤ (⟪transverseMaterialOperator D A w,w⟫_ℂ).re) :
    retainedGapForm u - errorForm z ≤ (⟪transverseMaterialOperator D A u,u⟫_ℂ).re := by
  let v := transverseBlockRestriction (highTransverse β e) u
  let w := transverseBlockRestriction (lowTransverse β e) u
  let Q := transverseMaterialOperator D A
  let I := highInternalOperator β e D A
  let C := crossComponentOperator β e A
  have hhigh := highInternalOperator_pairing_ge β e he D retainedGapDiagonal A
    (fun x => by rw [retainedGapDiagonal_pairing]; exact hMean x)
    (fun q x => by rw [retainedGapDiagonal_pairing]; exact hLine q x) u
  change (⟪transverseDiagonalBlock retainedGapDiagonal v,v⟫_ℂ).re ≤ (⟪I u,u⟫_ℂ).re at hhigh
  rw [retainedGapDiagonal_pairing] at hhigh
  have hh : (⟪Q v,v⟫_ℂ).re = (⟪I u,u⟫_ℂ).re + (⟪C u,u⟫_ℂ).re := by
    have h := congrArg (fun x : RetainedBlocks => (⟪x,u⟫_ℂ).re)
      (highMaterialOperator_eq_internal_add_cross β e D A u)
    rw [restriction_inner_transfer, inner_add_left, Complex.add_re] at h
    exact h
  have hvw : v + w = u := transverseRestriction_add_compl (highTransverse β e) u
  have hAdj : Q.adjoint = Q := transverseMaterialOperator_selfAdjoint D hD A
  have hMixSymm : (⟪Q v,w⟫_ℂ).re = (⟪Q w,v⟫_ℂ).re := by
    have h := ContinuousLinearMap.adjoint_inner_right Q v w
    rw [hAdj] at h
    rw [← h]
    exact (congrArg Complex.re (inner_conj_symm _ _)).symm
  have hFull : (⟪Q u,u⟫_ℂ).re =
      (⟪Q v,v⟫_ℂ).re + (⟪Q w,w⟫_ℂ).re + 2 * (⟪Q w,v⟫_ℂ).re := by
    rw [← hvw, map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re, hMixSymm]
    ring
  have hoff := (abs_le.mp (offComponentPairing_le β e A hA u hu z hz hB)).1
  have hmix := (abs_le.mp (by
    simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
      highLowPairing_le β e D A hA u hu z hz hB :
    |2 * (⟪Q w,v⟫_ℂ).re| ≤ 2 * ∑ q, crossPair q z / (diskWidth : ℝ))).1
  have hlow := lowLowPairing_le β e u hu z hB (hLow w)
  change retainedGapForm w - (⟪Q w,w⟫_ℂ).re ≤ lowDiskPairCost z at hlow
  rw [retainedGapForm_split β e, errorForm_eq_threeCosts]
  change retainedGapForm v + retainedGapForm w - _ ≤ (⟪Q u,u⟫_ℂ).re
  linarith only [hhigh, hh, hoff, hmix, hlow, hFull]

end PeriodicAcoustic.Class59
