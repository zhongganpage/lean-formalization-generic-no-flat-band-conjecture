import PeriodicAcoustic.Class65MiddleExteriorForce
import PeriodicAcoustic.Class65MiddleLiteralExterior

/-! The exact archive lower comparison controls the Schur complement of
every disjoint finite section off the literal source core. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

private theorem annulusBoundaryWeight_nonneg (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (hOutside : ∀ n t, n ∉ F → (r.pad : ℚ) < r.exteriorWeight F n t)
    (j : AnnulusBoundaryIndex F) : 0 ≤ r.exteriorWeight F j.2.val j.1 :=
  (Nat.cast_nonneg r.pad).trans (hOutside j.2.val j.1 (Finset.mem_sdiff.mp j.2.prop).2).le

set_option maxRecDepth 4096 in
theorem exists_literalExteriorEquiv_and_lowerSchur (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false) (e : ℝ)
    (T : Finset TransverseIndex) (hDisj : Disjoint r.literalMiddleAnnulusCore T)
    (he : e ∈ r.energies) :
    let F := r.literalMiddleAnnulusCore
    let C := annulusExteriorCross F T
    ∃ D : ExteriorSpace T ≃L[ℂ] ExteriorSpace T,
      D.toContinuousLinearMap = r.exteriorOperator e T ∧
      ‖D.symm.toContinuousLinearMap‖ ≤ (r.pad : ℝ)⁻¹ ∧
      ∀ u : ExteriorSpace F, (inner ℂ u ((r.annulusLowerMatrix F).toEuclideanLin u)).re ≤
        (inner ℂ u (r.exteriorOperator e F u-C (D.symm (C.adjoint u)))).re := by
  intro F C
  obtain ⟨D,hD,_⟩ := r.exists_literalExteriorWeightedEquiv hr hInertia e T hDisj he
  refine ⟨D,hD,r.norm_literalExteriorInverse_le hr hInertia e T hDisj he D hD,fun u => ?_⟩
  have hWeight := r.exteriorWeight_pos_of_disjoint_literalCore hr hInertia T hDisj
  have hOutside : ∀ n t, n ∉ F → (r.pad : ℚ) < r.exteriorWeight F n t :=
    r.pad_lt_exteriorWeight_of_outside_literal_core hr hInertia
  have hBoundary := annulusBoundaryWeight_nonneg r F hOutside
  exact annulusLowerMatrix_le_finiteSchur r F T hDisj e he hWeight hBoundary D hD u

end PeriodicAcoustic.Class65.MiddleWindowRow
