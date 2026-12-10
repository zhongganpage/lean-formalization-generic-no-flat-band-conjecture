import PeriodicAcoustic.Class65MiddleExteriorForm
import PeriodicAcoustic.Class65MiddleWeightedExterior
import PeriodicAcoustic.Class63FiniteSectionEquiv

/-! The finite rotated exterior signed form yields an actual weighted
resolvent in the Euclidean coefficient space. -/

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65

open Class63

private def euclideanDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.diagonal w).toEuclideanLin

private theorem euclideanDiagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) (x : EuclideanSpace ℂ ι) (j : ι) :
    euclideanDiagonal w x j = w j*x j := by
  change (Matrix.diagonal w *ᵥ x.ofLp) j = _
  rw [Matrix.mulVec_diagonal]

private theorem norm_euclideanDiagonal_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) (x : EuclideanSpace ℂ ι) :
    ‖euclideanDiagonal w x‖^2 = ∑ j, ‖w j‖^2*‖x j‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [euclideanDiagonal_apply,norm_mul,mul_pow]

private def euclideanDiagonalEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) (h : ∀ j, w j ≠ 0) :
    EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι :=
  ({ euclideanDiagonal w with
      invFun := euclideanDiagonal (fun j => (w j)⁻¹)
      left_inv := fun x => by
        apply PiLp.ext
        intro j
        change euclideanDiagonal (fun j => (w j)⁻¹) (euclideanDiagonal w x) j = x j
        rw [euclideanDiagonal_apply,euclideanDiagonal_apply,← mul_assoc,inv_mul_cancel₀ (h j),one_mul]
      right_inv := fun x => by
        apply PiLp.ext
        intro j
        change euclideanDiagonal w (euclideanDiagonal (fun j => (w j)⁻¹) x) j = x j
        rw [euclideanDiagonal_apply,euclideanDiagonal_apply,← mul_assoc,mul_inv_cancel₀ (h j),one_mul] } :
    EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι).toContinuousLinearEquiv

private theorem euclideanDiagonal_real_isSelfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) : IsSelfAdjoint
      (euclideanDiagonal (fun j => (w j : ℂ))).toContinuousLinearMap := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℂ (euclideanDiagonal (fun j => (w j : ℂ)) x j) (y j) =
    inner ℂ (x j) (euclideanDiagonal (fun j => (w j : ℂ)) y j)
  simp only [euclideanDiagonal_apply,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

namespace MiddleWindowRow

abbrev ExteriorSpace (T : Finset TransverseIndex) := EuclideanSpace ℂ (LiftRow × T)

def exteriorOperator (r : MiddleWindowRow) (e : ℝ) (T : Finset TransverseIndex) :
    ExteriorSpace T →L[ℂ] ExteriorSpace T :=
  (r.exteriorMatrix e T).toEuclideanLin.toContinuousLinearMap

def exteriorSignatureIsometry (r : MiddleWindowRow) (T : Finset TransverseIndex) :
    ExteriorSpace T →ₗᵢ[ℂ] ExteriorSpace T where
  toLinearMap := euclideanDiagonal (fun j => (r.exteriorSign T j : ℂ))
  norm_map' x := by
    have h (j : LiftRow × T) : ‖(r.exteriorSign T j : ℂ)‖ = 1 := by
      rcases r.liftRowSignature_eq_one_or_neg_one j.2.val j.1 with h|h <;>
        simp [exteriorSign,h]
    have hSq : ‖euclideanDiagonal (fun j => (r.exteriorSign T j : ℂ)) x‖^2 = ‖x‖^2 := by
      rw [norm_euclideanDiagonal_sq,PiLp.norm_sq_eq_of_L2]
      simp only [h,one_pow,one_mul]
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using congrArg Real.sqrt hSq

theorem exteriorSignatureIsometry_apply (r : MiddleWindowRow) (T : Finset TransverseIndex)
    (x : ExteriorSpace T) (i : LiftRow × T) :
    r.exteriorSignatureIsometry T x i = (r.exteriorSign T i : ℂ)*x i :=
  euclideanDiagonal_apply _ _ _

theorem exteriorOperator_signed_inner_eq (r : MiddleWindowRow) (e : ℝ)
    (T : Finset TransverseIndex) (x : ExteriorSpace T) :
    (inner ℂ (r.exteriorSignatureIsometry T x) (r.exteriorOperator e T x)).re =
      finiteSignedQuadratic (r.exteriorMatrix e T) (r.exteriorSign T) x.ofLp := by
  rw [PiLp.inner_apply,Complex.re_sum]
  change (∑ i, (inner ℂ (r.exteriorSignatureIsometry T x i)
    ((r.exteriorMatrix e T *ᵥ x.ofLp) i)).re) =
      ∑ i, ∑ j, r.exteriorSign T i*(conj (x i)*r.exteriorMatrix e T i j*x j).re
  apply Finset.sum_congr rfl
  intro i _
  simp only [exteriorSignatureIsometry_apply,RCLike.inner_apply',Matrix.mulVec,
    dotProduct,map_mul,Complex.conj_ofReal,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : ((r.exteriorSign T i : ℂ)*conj (x i))*(r.exteriorMatrix e T i j*x j) =
      (r.exteriorSign T i : ℂ)*(conj (x i)*r.exteriorMatrix e T i j*x j) := by ring
  rw [h]
  simp [Complex.mul_re]

def exteriorWeightSqrtEquiv (r : MiddleWindowRow) (F T : Finset TransverseIndex)
    (hWeight : ∀ i : LiftRow × T, 0 < r.exteriorWeight F i.2.val i.1) :
    ExteriorSpace T ≃L[ℂ] ExteriorSpace T :=
  euclideanDiagonalEquiv (fun i => (Real.sqrt (r.exteriorWeight F i.2.val i.1 : ℝ) : ℂ))
    (fun i => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast hWeight i)).ne')

theorem exteriorWeightSqrtEquiv_isSelfAdjoint (r : MiddleWindowRow)
    (F T : Finset TransverseIndex) (hWeight : ∀ i : LiftRow × T, 0 < r.exteriorWeight F i.2.val i.1) :
    IsSelfAdjoint (r.exteriorWeightSqrtEquiv F T hWeight).toContinuousLinearMap :=
  euclideanDiagonal_real_isSelfAdjoint _

theorem exteriorWeightSqrtEquiv_norm_sq (r : MiddleWindowRow) (F T : Finset TransverseIndex)
    (hWeight : ∀ i : LiftRow × T, 0 < r.exteriorWeight F i.2.val i.1) (x : ExteriorSpace T) :
    ‖r.exteriorWeightSqrtEquiv F T hWeight x‖^2 =
      ∑ i, (r.exteriorWeight F i.2.val i.1 : ℝ)*‖x i‖^2 := by
  change ‖euclideanDiagonal
    (fun i => (Real.sqrt (r.exteriorWeight F i.2.val i.1 : ℝ) : ℂ)) x‖^2 = _
  rw [norm_euclideanDiagonal_sq]
  apply Finset.sum_congr rfl
  intro i _
  have h : 0 ≤ (r.exteriorWeight F i.2.val i.1 : ℝ) := by exact_mod_cast (hWeight i).le
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt h]

theorem exteriorWeightSqrtEquiv_comm_signature (r : MiddleWindowRow) (F T : Finset TransverseIndex)
    (hWeight : ∀ i : LiftRow × T, 0 < r.exteriorWeight F i.2.val i.1) (x : ExteriorSpace T) :
    r.exteriorWeightSqrtEquiv F T hWeight (r.exteriorSignatureIsometry T x) =
      r.exteriorSignatureIsometry T (r.exteriorWeightSqrtEquiv F T hWeight x) := by
  let z (i : LiftRow × T) : ℂ := Real.sqrt (r.exteriorWeight F i.2.val i.1 : ℝ)
  apply PiLp.ext
  intro i
  change euclideanDiagonal z (euclideanDiagonal (fun j => (r.exteriorSign T j : ℂ)) x) i =
    euclideanDiagonal (fun j => (r.exteriorSign T j : ℂ)) (euclideanDiagonal z x) i
  simp only [euclideanDiagonal_apply]
  ring

theorem exteriorWeightSqrtEquiv_symm_norm_sq (r : MiddleWindowRow) (F T : Finset TransverseIndex)
    (hWeight : ∀ i : LiftRow × T, 0 < r.exteriorWeight F i.2.val i.1) (x : ExteriorSpace T) :
    ‖(r.exteriorWeightSqrtEquiv F T hWeight).symm x‖^2 =
      ∑ i, (r.exteriorWeight F i.2.val i.1 : ℝ)⁻¹*‖x i‖^2 := by
  change ‖euclideanDiagonal
    (fun i => (Real.sqrt (r.exteriorWeight F i.2.val i.1 : ℝ) : ℂ)⁻¹) x‖^2 = _
  rw [norm_euclideanDiagonal_sq]
  apply Finset.sum_congr rfl
  intro i _
  have h : 0 ≤ (r.exteriorWeight F i.2.val i.1 : ℝ) := by exact_mod_cast (hWeight i).le
  simp [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt h]

theorem exteriorOperator_weighted_coercive (r : MiddleWindowRow) (e : ℝ)
    (F T : Finset TransverseIndex) (hDisj : Disjoint F T) (he : e ∈ r.energies)
    (hWeight : ∀ i : LiftRow × T, 0 < r.exteriorWeight F i.2.val i.1) (x : ExteriorSpace T) :
    ‖r.exteriorWeightSqrtEquiv F T hWeight x‖^2 ≤
      (inner ℂ (r.exteriorSignatureIsometry T x) (r.exteriorOperator e T x)).re := by
  rw [r.exteriorWeightSqrtEquiv_norm_sq,r.exteriorOperator_signed_inner_eq]
  exact r.exterior_signed_coercivity e F T hDisj he x.ofLp

/-- Each finite exterior has a genuine inverse, with unit bound between
the two source square-root weights. -/
theorem exists_exteriorWeightedEquiv (r : MiddleWindowRow) (e : ℝ)
    (F T : Finset TransverseIndex) (hDisj : Disjoint F T) (he : e ∈ r.energies)
    (hWeight : ∀ i : LiftRow × T, 0 < r.exteriorWeight F i.2.val i.1) :
    ∃ D : ExteriorSpace T ≃L[ℂ] ExteriorSpace T,
      D.toContinuousLinearMap = r.exteriorOperator e T ∧
      ∀ f, ‖r.exteriorWeightSqrtEquiv F T hWeight
        (D.symm (r.exteriorWeightSqrtEquiv F T hWeight f))‖ ≤ ‖f‖ := by
  let A := r.exteriorOperator e T
  let W := r.exteriorWeightSqrtEquiv F T hWeight
  let S := r.exteriorSignatureIsometry T
  have hCoercive := r.exteriorOperator_weighted_coercive e F T hDisj he hWeight
  have hInj : Function.Injective A := (injective_iff_map_eq_zero A).mpr fun x hx => by
    have h := hCoercive x
    change ‖W x‖^2 ≤ (inner ℂ (S x) (A x)).re at h
    rw [hx,inner_zero_right,Complex.zero_re] at h
    have hW : W x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (W x)])
    exact W.injective (hW.trans (W.map_zero).symm)
  have hSurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hInj
  let D := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  refine ⟨D,rfl,fun f => norm_weightedExteriorSolve_le D W S ?_ ?_ hCoercive f⟩
  · exact r.exteriorWeightSqrtEquiv_isSelfAdjoint F T hWeight
  · exact r.exteriorWeightSqrtEquiv_comm_signature F T hWeight

end MiddleWindowRow
end PeriodicAcoustic.Class65
