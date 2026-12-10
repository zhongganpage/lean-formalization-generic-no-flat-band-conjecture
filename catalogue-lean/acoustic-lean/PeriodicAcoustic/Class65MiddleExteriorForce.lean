import PeriodicAcoustic.Class65MiddleExteriorHilbert
import PeriodicAcoustic.Class65MiddleCoreEnergyComparison
import PeriodicAcoustic.Class65MiddleWeightedGram
import PeriodicAcoustic.Class63BoundaryGramSparse

/-! The reciprocal-weight forcing from any exterior section is bounded
by the full boundary Gram in the source lower comparison. -/

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65

open Class63 Class59 MiddleWindowRow

def annulusExteriorCrossMatrix (F T : Finset TransverseIndex) :
    Matrix (AnnulusCoreIndex F) (LiftRow × T) ℂ :=
  fun i j => (rotatedLiftPotential (i.2.val-j.2.val) i.1 j.1).toComplex

def annulusExteriorCross (F T : Finset TransverseIndex) :
    ExteriorSpace T →L[ℂ] ExteriorSpace F :=
  (annulusExteriorCrossMatrix F T).toEuclideanLin.toContinuousLinearMap

private def forcingComponent (F : Finset TransverseIndex) (u : ExteriorSpace F)
    (j : LiftRow) (n : TransverseIndex) : ℂ :=
  ∑ i : AnnulusCoreIndex F,
    conj ((rotatedLiftPotential (i.2.val-n) i.1 j).toComplex)*u i

private theorem forcingComponent_zero_off_boundary (F : Finset TransverseIndex)
    (u : ExteriorSpace F) (j : LiftRow) (n : TransverseIndex)
    (hn : n ∉ F) (hB : n ∉ boundaryTransverseLabels F) :
    forcingComponent F u j n = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hq : i.2.val-n ∉ liftFrequencyBox := by
    intro hq
    apply hB (incidentExteriorLabels_subset F i.2.prop _)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i.2.val-n,hq,by abel⟩,hn⟩
  simp [rotatedLiftPotential_zero_outside _ _ _ hq]

private theorem annulusExteriorCross_adjoint_apply (F T : Finset TransverseIndex)
    (u : ExteriorSpace F) (j : LiftRow × T) :
    (annulusExteriorCross F T).adjoint u j = forcingComponent F u j.1 j.2.val := by
  have h : (annulusExteriorCross F T).adjoint.toLinearMap =
      ((annulusExteriorCrossMatrix F T)ᴴ).toEuclideanLin := by
    have hLin : (annulusExteriorCross F T).toLinearMap = (annulusExteriorCrossMatrix F T).toEuclideanLin := rfl
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,← hLin,ContinuousLinearMap.adjoint_toLinearMap]
  change (annulusExteriorCross F T).adjoint.toLinearMap u j = _
  rw [h]
  change ((annulusExteriorCrossMatrix F T)ᴴ *ᵥ u.ofLp) j = _
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,annulusExteriorCrossMatrix,
    Complex.star_def,forcingComponent]

private theorem real_inner_toEuclideanLin (F : Finset TransverseIndex)
    (A : Matrix (AnnulusCoreIndex F) (AnnulusCoreIndex F) ℂ) (u : ExteriorSpace F) :
    (inner ℂ u (A.toEuclideanLin u)).re = (star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)).re := by
  rw [PiLp.inner_apply]
  change (∑ i, inner ℂ (u i) ((A *ᵥ u.ofLp) i)).re = _
  simp only [dotProduct,RCLike.inner_apply',Pi.star_apply,Complex.star_def]

private theorem weightedForcing_sum_over_labels (r : MiddleWindowRow)
    (F T : Finset TransverseIndex) (u : ExteriorSpace F) :
    (∑ j : LiftRow × T, (r.exteriorWeight F j.2.val j.1 : ℝ)⁻¹*
      ‖forcingComponent F u j.1 j.2.val‖^2) =
      ∑ t : LiftRow, ∑ n ∈ T, (r.exteriorWeight F n t : ℝ)⁻¹*‖forcingComponent F u t n‖^2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  let f (n : TransverseIndex) := (r.exteriorWeight F n t : ℝ)⁻¹*‖forcingComponent F u t n‖^2
  change (∑ n : T, f n.val) = ∑ n ∈ T, f n
  have hAttach : (Finset.univ : Finset T) = T.attach := by ext j; simp
  rw [hAttach]
  exact Finset.sum_attach T f

theorem norm_weighted_annulusExteriorForcing_sq_le (r : MiddleWindowRow)
    (F T : Finset TransverseIndex) (hDisj : Disjoint F T)
    (hWeight : ∀ j : LiftRow × T, 0 < r.exteriorWeight F j.2.val j.1)
    (hBoundary : ∀ j : AnnulusBoundaryIndex F, 0 ≤ r.exteriorWeight F j.2.val j.1)
    (u : ExteriorSpace F) :
    ‖(r.exteriorWeightSqrtEquiv F T hWeight).symm ((annulusExteriorCross F T).adjoint u)‖^2 ≤
      (inner ℂ u ((annulusExteriorWeightedGram r F).toEuclideanLin u)).re := by
  rw [r.exteriorWeightSqrtEquiv_symm_norm_sq,real_inner_toEuclideanLin,
    annulusExteriorWeightedGram_quadratic]
  simp only [annulusExteriorCross_adjoint_apply,annulusBoundaryInverseWeight]
  have hForcing (j : AnnulusBoundaryIndex F) :
      ((annulusBoundaryMatrix F)ᴴ *ᵥ u.ofLp) j = forcingComponent F u j.1 j.2.val := by
    simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,annulusBoundaryMatrix,
      Complex.star_def,forcingComponent]
  simp only [hForcing,weightedForcing_sum_over_labels]
  apply Finset.sum_le_sum
  intro t _
  let B := boundaryTransverseLabels F
  let f (n : TransverseIndex) := (r.exteriorWeight F n t : ℝ)⁻¹*‖forcingComponent F u t n‖^2
  change ∑ n ∈ T, f n ≤ ∑ n ∈ B, f n
  have hSupport : ∑ n ∈ T ∩ B, f n = ∑ n ∈ T, f n := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn hnB
    have hF : n ∉ F := fun hF => Finset.disjoint_left.mp hDisj hF hn
    have hNotB : n ∉ B := fun hB => hnB (Finset.mem_inter.mpr ⟨hn,hB⟩)
    simp [f,forcingComponent_zero_off_boundary F u t n hF hNotB]
  rw [← hSupport]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
  intro n hn _
  have hw : 0 ≤ (r.exteriorWeight F n t : ℝ) := by
    exact_mod_cast hBoundary (t,⟨n,hn⟩)
  exact mul_nonneg (inv_nonneg.mpr hw) (sq_nonneg _)

theorem annulusLowerMatrix_re_inner (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (u : ExteriorSpace F) :
    (inner ℂ u ((r.annulusLowerMatrix F).toEuclideanLin u)).re =
      (inner ℂ u (r.exteriorOperator ((r.lowerEnergy+r.upperEnergy)/2) F u)).re -
      (r.upperEnergy-r.lowerEnergy)/2*‖u‖^2 -
      (inner ℂ u ((annulusExteriorWeightedGram r F).toEuclideanLin u)).re := by
  let d := (r.upperEnergy-r.lowerEnergy)/2
  have h : (r.annulusLowerMatrix F).toEuclideanLin u =
      r.exteriorOperator ((r.lowerEnergy+r.upperEnergy)/2) F u -
        (d : ℂ) • u - (annulusExteriorWeightedGram r F).toEuclideanLin u := by
    apply PiLp.ext
    intro i
    rw [r.annulusLowerMatrix_eq_midpoint]
    change (((r.exteriorMatrix ((r.lowerEnergy+r.upperEnergy)/2) F -
        Matrix.diagonal (fun _ => (d : ℂ)) - annulusExteriorWeightedGram r F) *ᵥ u.ofLp) i) =
      (((r.exteriorMatrix ((r.lowerEnergy+r.upperEnergy)/2) F) *ᵥ u.ofLp) i) -
        (d : ℂ)*u i - ((annulusExteriorWeightedGram r F) *ᵥ u.ofLp) i
    rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Pi.sub_apply,Pi.sub_apply,Matrix.mulVec_diagonal]
  have hNorm : (inner ℂ u u).re = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  rw [h,inner_sub_right,inner_sub_right,inner_smul_right,Complex.sub_re,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hNorm]

/-- The source's one-sided matrix bounds the actual finite exterior
Schur complement throughout the closed row. -/
theorem annulusLowerMatrix_le_finiteSchur (r : MiddleWindowRow) (F T : Finset TransverseIndex)
    (hDisj : Disjoint F T) (e : ℝ) (he : e ∈ r.energies)
    (hWeight : ∀ j : LiftRow × T, 0 < r.exteriorWeight F j.2.val j.1)
    (hBoundary : ∀ j : AnnulusBoundaryIndex F, 0 ≤ r.exteriorWeight F j.2.val j.1)
    (D : ExteriorSpace T ≃L[ℂ] ExteriorSpace T)
    (hD : D.toContinuousLinearMap = r.exteriorOperator e T) (u : ExteriorSpace F) :
    let C := annulusExteriorCross F T
    (inner ℂ u ((r.annulusLowerMatrix F).toEuclideanLin u)).re ≤
      (inner ℂ u (r.exteriorOperator e F u-C (D.symm (C.adjoint u)))).re := by
  intro C
  let W := r.exteriorWeightSqrtEquiv F T hWeight
  let S := r.exteriorSignatureIsometry T
  have hCoercive (x : ExteriorSpace T) : ‖W x‖^2 ≤ (inner ℂ (S x) (D x)).re := by
    change _ ≤ (inner ℂ (S x) (D.toContinuousLinearMap x)).re
    rw [hD]
    exact r.exteriorOperator_weighted_coercive e F T hDisj he hWeight x
  rw [annulusLowerMatrix_re_inner]
  refine (sub_le_sub_left
    (norm_weighted_annulusExteriorForcing_sq_le r F T hDisj hWeight hBoundary u) _).trans ?_
  exact weightedExteriorSchur_lower (r.exteriorOperator e F)
    (r.exteriorOperator ((r.lowerEnergy+r.upperEnergy)/2) F) C D W S
    (r.exteriorWeightSqrtEquiv_isSelfAdjoint F T hWeight)
    (r.exteriorWeightSqrtEquiv_comm_signature F T hWeight)
    hCoercive (r.norm_exteriorOperator_sub_midpoint_le_radius e F he) u

end PeriodicAcoustic.Class65
