import PeriodicAcoustic.Class56BlockRowNorm
import PeriodicAcoustic.Class65MiddleExteriorForce
import PeriodicAcoustic.Class65MiddleRotatedCaps

/-! The exact rotated coefficient masses bound the coupling norm uniformly
over the finite core and exterior sections. -/

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class65

open Class63 Class59 MiddleWindowRow

private theorem norm_rotatedPotential_le (q : TransverseIndex) (i j : LiftRow) :
    ‖(rotatedLiftPotential q i j).toComplex‖ ≤
      (gaussianCoefficientAbsBound (rotatedLiftPotential q i j) : ℝ) := by
  simpa only [gaussianCoefficientAbsBound,GaussianRat.toComplex_eq,Rat.cast_add,Rat.cast_abs]
    using Complex.norm_le_abs_re_add_abs_im (rotatedLiftPotential q i j).toComplex

private theorem sum_rotatedPotential_norm_over_targets_le (T : Finset TransverseIndex)
    (m : TransverseIndex) (i j : LiftRow) :
    (∑ n : T, ‖(rotatedLiftPotential (m-n.val) i j).toComplex‖) ≤
      ∑ q ∈ liftFrequencyBox, (gaussianCoefficientAbsBound (rotatedLiftPotential q i j) : ℝ) := by
  let f (q : TransverseIndex) := ‖(rotatedLiftPotential q i j).toComplex‖
  let U := T.filter fun n => m-n ∈ liftFrequencyBox
  change (∑ n : T, f (m-n.val)) ≤ _
  have hAttach : (Finset.univ : Finset T) = T.attach := by ext n; simp
  rw [hAttach,Finset.sum_attach T (fun n => f (m-n))]
  have hRestrict : (∑ n ∈ U, f (m-n)) = ∑ n ∈ T, f (m-n) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hNot
    have hq : m-n ∉ liftFrequencyBox := by
      simpa only [U,Finset.mem_filter,hn,true_and] using hNot
    simp [f,rotatedLiftPotential_zero_outside _ _ _ hq]
  have hInj : Set.InjOn (fun n : TransverseIndex => m-n) (↑U : Set TransverseIndex) := by
    intro x _ y _ h
    change m-x = m-y at h
    exact sub_right_injective h
  have hSubset : (U.image fun n => m-n) ⊆ liftFrequencyBox := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hn).2
  rw [← hRestrict,← Finset.sum_image hInj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => norm_nonneg _)).trans
    (Finset.sum_le_sum fun q _ => norm_rotatedPotential_le q i j)

private theorem sum_norm_annulusExteriorCrossMatrix_row_le (F T : Finset TransverseIndex)
    (i : AnnulusCoreIndex F) : ∑ j, ‖annulusExteriorCrossMatrix F T i j‖ ≤ 14 := by
  rw [Fintype.sum_prod_type]
  have hi : (rotatedLiftRowMass i.1 : ℝ) ≤ 14 := by
    exact_mod_cast (rotatedLiftRowMass_lt_fourteen i.1).le
  refine le_trans (Finset.sum_le_sum (fun j _ =>
    sum_rotatedPotential_norm_over_targets_le T i.2.val i.1 j)) ?_
  simpa only [rotatedLiftRowMass,Rat.cast_sum] using hi

private theorem norm_annulusExteriorCrossMatrix_symm (F T : Finset TransverseIndex)
    (i : AnnulusCoreIndex F) (j : LiftRow × T) :
    ‖annulusExteriorCrossMatrix F T i j‖ = ‖annulusExteriorCrossMatrix T F j i‖ := by
  unfold annulusExteriorCrossMatrix
  rw [show j.2.val-i.2.val = -(i.2.val-j.2.val) by abel,rotatedLiftPotential_neg,Complex.norm_conj]

theorem norm_annulusExteriorCross_le_fourteen (F T : Finset TransverseIndex) :
    ‖annulusExteriorCross F T‖ ≤ 14 := by
  let B (i : AnnulusCoreIndex F) (j : LiftRow × T) : ℂ →L[ℂ] ℂ :=
    annulusExteriorCrossMatrix F T i j • ContinuousLinearMap.id ℂ ℂ
  have hB : Class56.blockRowOperator B = annulusExteriorCross F T := by
    ext x i
    rw [Class56.blockRowOperator_apply]
    change (∑ j, B i j (x j)) = ((annulusExteriorCrossMatrix F T) *ᵥ x.ofLp) i
    simp only [B,_root_.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
      Matrix.mulVec,dotProduct]
  rw [← hB]
  refine Class56.norm_blockRowOperator_le B (fun i j => ‖annulusExteriorCrossMatrix F T i j‖)
    (by norm_num) ?_ (sum_norm_annulusExteriorCrossMatrix_row_le F T) ?_
  · intro i j
    simp [B,norm_smul]
  · intro j
    simpa only [norm_annulusExteriorCrossMatrix_symm F T] using
      (sum_norm_annulusExteriorCrossMatrix_row_le T F j)

theorem annulusExteriorCross_adjoint_eq_swap (F T : Finset TransverseIndex) :
    (annulusExteriorCross F T).adjoint = annulusExteriorCross T F := by
  have hLin : (annulusExteriorCross F T).toLinearMap = (annulusExteriorCrossMatrix F T).toEuclideanLin :=
    rfl
  have hAdj : (annulusExteriorCross F T).adjoint.toLinearMap =
      ((annulusExteriorCrossMatrix F T)ᴴ).toEuclideanLin := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,← hLin,ContinuousLinearMap.adjoint_toLinearMap]
  have hMatrix : (annulusExteriorCrossMatrix F T)ᴴ = annulusExteriorCrossMatrix T F := by
    ext i j
    simp only [Matrix.conjTranspose_apply,annulusExteriorCrossMatrix,Complex.star_def]
    rw [show i.2.val-j.2.val = -(j.2.val-i.2.val) by abel,rotatedLiftPotential_neg]
  apply ContinuousLinearMap.ext
  intro x
  change (annulusExteriorCross F T).adjoint.toLinearMap x =
    (annulusExteriorCrossMatrix T F).toEuclideanLin x
  rw [hAdj,hMatrix]

end PeriodicAcoustic.Class65
