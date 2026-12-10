import PeriodicAcoustic.Class65MiddleRotatedCaps
import PeriodicAcoustic.Class65MiddleExteriorHilbert

/-! Every finite truncation disjoint from the literal annulus core has
a weighted exterior resolvent on the entire source interval. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

set_option maxRecDepth 4096 in
theorem exteriorWeight_pos_of_disjoint_literalCore (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false)
    (T : Finset TransverseIndex) (hDisj : Disjoint r.literalMiddleAnnulusCore T)
    (i : LiftRow × T) :
    0 < r.exteriorWeight r.literalMiddleAnnulusCore i.2.val i.1 := by
  have hm : i.2.val ∉ r.literalMiddleAnnulusCore :=
    fun h => Finset.disjoint_left.mp hDisj h i.2.prop
  exact (Nat.cast_nonneg r.pad).trans_lt
    (r.pad_lt_exteriorWeight_of_outside_literal_core hr hInertia i.2.val i.1 hm)

set_option maxRecDepth 4096 in
theorem exists_literalExteriorWeightedEquiv (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false) (e : ℝ)
    (T : Finset TransverseIndex) (hDisj : Disjoint r.literalMiddleAnnulusCore T)
    (he : e ∈ r.energies) :
    let F := r.literalMiddleAnnulusCore
    let hWeight := r.exteriorWeight_pos_of_disjoint_literalCore hr hInertia T hDisj
    ∃ D : ExteriorSpace T ≃L[ℂ] ExteriorSpace T,
      D.toContinuousLinearMap = r.exteriorOperator e T ∧
      ∀ f, ‖r.exteriorWeightSqrtEquiv F T hWeight
        (D.symm (r.exteriorWeightSqrtEquiv F T hWeight f))‖ ≤ ‖f‖ :=
  r.exists_exteriorWeightedEquiv e r.literalMiddleAnnulusCore T hDisj he _

set_option maxRecDepth 4096 in
/-- The unweighted inverse estimate is uniform in the finite exterior. -/
theorem norm_literalExteriorInverse_le (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false) (e : ℝ)
    (T : Finset TransverseIndex) (hDisj : Disjoint r.literalMiddleAnnulusCore T)
    (he : e ∈ r.energies) (D : ExteriorSpace T ≃L[ℂ] ExteriorSpace T)
    (hD : D.toContinuousLinearMap = r.exteriorOperator e T) :
    ‖D.symm.toContinuousLinearMap‖ ≤ (r.pad : ℝ)⁻¹ := by
  let F := r.literalMiddleAnnulusCore
  let hWeight := r.exteriorWeight_pos_of_disjoint_literalCore hr hInertia T hDisj
  let S := r.exteriorSignatureIsometry T
  have hFields := List.all_eq_true.mp middleWindowRows_fieldsValid r hr
  have hBounds : 0 ≤ r.phaseCode ∧ r.phaseCode < 64 ∧ 0 < r.pad ∧ r.pad ≤ 23 := by
    simpa [MiddleWindowRow.fieldsValid,hInertia] using hFields
  have hPad : (0 : ℝ) < r.pad := by exact_mod_cast hBounds.2.2.1
  have hEval (x : ExteriorSpace T) : D x = r.exteriorOperator e T x :=
    congrArg (fun A : ExteriorSpace T →L[ℂ] ExteriorSpace T => A x) hD
  have hFloor (x : ExteriorSpace T) : (r.pad : ℝ)*‖x‖ ≤ ‖D x‖ := by
    have hLower : (r.pad : ℝ)*‖x‖^2 ≤ (inner ℂ (S x) (D x)).re := by
      rw [hEval]
      refine le_trans ?_ (r.exteriorOperator_weighted_coercive e F T hDisj he hWeight x)
      rw [r.exteriorWeightSqrtEquiv_norm_sq,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hm : i.2.val ∉ F := fun h => Finset.disjoint_left.mp hDisj h i.2.prop
      have h := r.pad_lt_exteriorWeight_of_outside_literal_core hr hInertia i.2.val i.1 hm
      have hw : (r.pad : ℝ) ≤ (r.exteriorWeight F i.2.val i.1 : ℝ) := by exact_mod_cast h.le
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    have hUpper : (inner ℂ (S x) (D x)).re ≤ ‖x‖*‖D x‖ := by
      rw [← S.norm_map x]
      exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _)
    rcases eq_or_lt_of_le (norm_nonneg x) with hx|hx
    · rw [← hx,mul_zero]
      exact norm_nonneg (D x)
    · exact le_of_mul_le_mul_left (by nlinarith only [hLower.trans hUpper]) hx
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hPad.le)
  intro y
  have h := hFloor (D.symm y)
  rw [D.apply_symm_apply] at h
  change ‖D.symm y‖ ≤ (r.pad : ℝ)⁻¹*‖y‖
  rw [mul_comm,← div_eq_mul_inv]
  exact (le_div_iff₀ hPad).mpr (by simpa only [mul_comm] using h)

end PeriodicAcoustic.Class65.MiddleWindowRow
