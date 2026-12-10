import PeriodicAcoustic.Class63FiniteLiftQuadratic
import PeriodicAcoustic.Class63FiniteExteriorPositive
import PeriodicAcoustic.Class63FiniteLiftTransfers

/-! The literal core and exterior partition has the exact Schur blocks
and a uniform bound on the boundary correction into the exterior. -/

noncomputable section

set_option maxRecDepth 1800
set_option maxHeartbeats 900000

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

theorem finiteLiftCrossPotential_norm_le (F E : Finset TransverseIndex) :
    ‖finiteLiftCrossPotential F E‖ ≤ ‖liftPotentialOperator‖ := by
  let I := (finiteRowsInsertIsometry (ι := LiftRow) E).toContinuousLinearMap
  let P := finiteRowsSection (ι := LiftRow) F
  have hI : ‖I‖ ≤ 1 := (finiteRowsInsertIsometry E).norm_toContinuousLinearMap_le
  have hP : ‖P‖ ≤ 1 := finiteRowsSection_norm_le F
  change ‖P.comp (liftPotentialOperator.comp I)‖ ≤ ‖liftPotentialOperator‖
  refine (P.opNorm_comp_le _).trans ?_
  calc
    _ ≤ 1*‖liftPotentialOperator.comp I‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ ≤ 1*(‖liftPotentialOperator‖*‖I‖) := mul_le_mul_of_nonneg_left
      (liftPotentialOperator.opNorm_comp_le I) zero_le_one
    _ ≤ ‖liftPotentialOperator‖ := by
      simpa only [one_mul,mul_one] using mul_le_mul_of_nonneg_left hI (norm_nonneg liftPotentialOperator)


theorem finiteLiftCrossPotential_adjoint (F E : Finset TransverseIndex) :
    (finiteLiftCrossPotential F E).adjoint = finiteLiftCrossPotential E F := by
  simp only [finiteLiftCrossPotential,finiteRowsSection,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,liftPotentialOperator_adjoint,ContinuousLinearMap.comp_assoc]

theorem finiteLiftPartition_blocks (F E S : Finset TransverseIndex)
    (hF : F ⊆ S) (hE : E ⊆ S) (hFE : Disjoint F E) (hC : F ∪ E = S)
    (r : WindowRow) (e : ℝ) (w : FiniteLiftRows F × FiniteLiftRows E) :
    let P := finiteRowsPartitionEquiv (ι := LiftRow) F E S hF hE hFE hC
    P.symm (finiteLiftOperator S r e (P w)) =
      (finiteLiftOperator F r e w.1+finiteLiftCrossPotential F E w.2,
        (finiteLiftCrossPotential F E).adjoint w.1+finiteLiftOperator E r e w.2) := by
  intro P
  have hP : P w = finiteRowsTransfer F S w.1+finiteRowsTransfer E S w.2 := rfl
  have hInv (z : FiniteLiftRows S) :
      P.symm z = (finiteRowsTransfer S F z,finiteRowsTransfer S E z) := rfl
  rw [hP,hInv]
  apply Prod.ext
  · simp only [map_add,finiteLiftOperator_transfer_same F S hF,
      finiteLiftOperator_transfer_cross F E S hF hE hFE]
  · simp only [map_add,finiteLiftOperator_transfer_same E S hE,
      finiteLiftOperator_transfer_cross E F S hE hF hFE.symm,finiteLiftCrossPotential_adjoint]


theorem finiteLiftPartition_quadratic (F E S : Finset TransverseIndex)
    (hF : F ⊆ S) (hE : E ⊆ S) (hFE : Disjoint F E) (hC : F ∪ E = S)
    (r : WindowRow) (e : ℝ) (w : FiniteLiftRows F × FiniteLiftRows E) :
    let P := finiteRowsPartitionEquiv (ι := LiftRow) F E S hF hE hFE hC
    (inner ℂ (P w) (finiteLiftOperator S r e (P w))).re =
      (inner ℂ w.1 (finiteLiftOperator F r e w.1+finiteLiftCrossPotential F E w.2)).re +
        (inner ℂ w.2 ((finiteLiftCrossPotential F E).adjoint w.1+finiteLiftOperator E r e w.2)).re := by
  intro P
  let y := finiteLiftOperator S r e (P w)
  change (inner ℂ (P w) y).re = _
  have hY : P.symm y =
      (finiteLiftOperator F r e w.1+finiteLiftCrossPotential F E w.2,
        (finiteLiftCrossPotential F E).adjoint w.1+finiteLiftOperator E r e w.2) :=
    finiteLiftPartition_blocks F E S hF hE hFE hC r e w
  have hInner := finiteRowsPartitionEquiv_inner F E S hF hE hFE hC w (P.symm y)
  change inner ℂ (P w) (P (P.symm y)) = _ at hInner
  rw [LinearEquiv.apply_symm_apply,hY] at hInner
  rw [hInner,Complex.add_re]

theorem finiteLiftPartition_copy_norm (F E S : Finset TransverseIndex)
    (hF : F ⊆ S) (hE : E ⊆ S) (hFE : Disjoint F E) (hC : F ∪ E = S)
    (w : FiniteLiftRows F × FiniteLiftRows E) :
    let P := finiteRowsPartitionEquiv (ι := LiftRow) F E S hF hE hFE hC
    let U := (finiteLiftCopyEquiv S) (P w)
    ‖U.1‖^2+‖U.2‖^2 = ‖w.1‖^2+‖w.2‖^2 := by
  intro P U
  change ‖finiteLiftCopy S (P w) false‖^2+‖finiteLiftCopy S (P w) true‖^2 = _
  rw [← finiteLiftCopy_norm_sq_add, norm_sq_eq_re_inner (𝕜 := ℂ),
    finiteRowsPartitionEquiv_inner]
  change (inner ℂ w.1 w.1+inner ℂ w.2 w.2).re = _
  rw [Complex.add_re]
  exact congrArg₂ (· + ·) (norm_sq_eq_re_inner (𝕜 := ℂ) w.1).symm
    (norm_sq_eq_re_inner (𝕜 := ℂ) w.2).symm

theorem finiteCoreRows_finrank_partition (F E S : Finset TransverseIndex)
    (hF : F ⊆ S) (hE : E ⊆ S) (hFE : Disjoint F E) (hC : F ∪ E = S) :
    Module.finrank ℂ (FiniteCoreRows F)+Module.finrank ℂ (FiniteCoreRows E) =
      Module.finrank ℂ (FiniteCoreRows S) := by
  simpa only [Module.finrank_prod] using
    (finiteRowsPartitionEquiv (ι := Fin 4) F E S hF hE hFE hC).finrank_eq

theorem finiteLiftExterior_adjoint_through_boundary (i : Fin 7) (S : Finset TransverseIndex) :
    let F := transverseDisk (windowRow i)
    let E := finiteExteriorLabels i S
    (finiteLiftCrossPotential F E).adjoint =
      (finiteRowsTransfer (boundaryTransverseLabels F) E).comp
        (finiteLiftCrossPotential (boundaryTransverseLabels F) F) := by
  intro F E
  have hFE : Disjoint F E := Finset.disjoint_left.mpr (fun _ hm he => (Finset.mem_sdiff.mp he).2 hm)
  apply ContinuousLinearMap.ext
  intro x
  rw [finiteLiftCrossPotential_adjoint,ContinuousLinearMap.comp_apply]
  exact finiteLiftCrossPotential_through_boundary F E hFE x


theorem exists_finiteLiftExteriorCorrection (i : Fin 7) (S : Finset TransverseIndex)
    (e : ℝ) (he : e ≤ ((windowRow i).upper : ℝ)) :
    let F := transverseDisk (windowRow i)
    let E := finiteExteriorLabels i S
    let C := finiteLiftCrossPotential F E
    ∃ V : FiniteLiftRows E ≃L[ℂ] FiniteLiftRows E,
      V.toContinuousLinearMap = finiteLiftOperator E (windowRow i) e ∧
      ‖V.symm.toContinuousLinearMap‖ ≤ ((windowRow i).exteriorInverseBound : ℝ) ∧
      ∃ Q : FiniteLiftRows F →L[ℂ] FiniteLiftRows E,
        V.toContinuousLinearMap.comp Q = C.adjoint ∧
        ‖Q‖ ≤ ((windowRow i).exteriorInverseBound : ℝ)*15 := by
  intro F E C
  obtain ⟨V,hV,hNorm⟩ := exists_finiteLiftExteriorEquiv S i e he
  let Q := V.symm.toContinuousLinearMap.comp C.adjoint
  refine ⟨V,hV,hNorm,Q,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    change V (V.symm (C.adjoint u)) = _
    exact V.apply_symm_apply _
  · have hD := (norm_nonneg V.symm.toContinuousLinearMap).trans hNorm
    have hC : ‖C.adjoint‖ ≤ (15 : ℝ) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (finiteLiftCrossPotential_norm_le F E).trans liftPotentialOperator_norm_lt_fifteen.le
    exact (V.symm.toContinuousLinearMap.opNorm_comp_le _).trans
      (mul_le_mul hNorm hC (norm_nonneg _) hD)

end PeriodicAcoustic.Class63
