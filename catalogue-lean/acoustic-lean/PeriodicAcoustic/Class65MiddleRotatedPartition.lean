import PeriodicAcoustic.Class65MiddleExteriorForce
import PeriodicAcoustic.Class63FiniteBoundaryGram
import PeriodicAcoustic.Class63FiniteRowsPartition

/-! The actual rotated finite section splits exactly into the literal
core, exterior and weighted-Schur interface blocks. -/

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

private theorem rotatedCrossAdjoint_eq_swap (F T : Finset TransverseIndex) :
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

private def sectionIncl {F S : Finset TransverseIndex} (hF : F ⊆ S)
    (i : LiftRow × F) : LiftRow × S :=
  (i.1,⟨i.2.val,hF i.2.prop⟩)

private theorem sectionIncl_injective {F S : Finset TransverseIndex} (hF : F ⊆ S) :
    Function.Injective (sectionIncl hF) :=
  fun _i _j h => Prod.ext (congrArg (Prod.fst : LiftRow × S → LiftRow) h)
    (Subtype.ext (congrArg (fun k : LiftRow × S => k.2.val) h))

private theorem finiteRowsTransfer_coordinateVector (F S : Finset TransverseIndex)
    (hF : F ⊆ S) (j : LiftRow × F) :
    finiteRowsTransfer F S (finiteLiftCoordinateVector F j) =
      finiteLiftCoordinateVector S (sectionIncl hF j) := by
  apply PiLp.ext
  intro i
  rw [finiteRowsTransfer_apply,finiteLiftCoordinateVector_apply]
  by_cases hi : i.2.val ∈ F
  · let i₀ : LiftRow × F := (i.1,⟨i.2.val,hi⟩)
    have he : sectionIncl hF i₀ = i := rfl
    rw [dite_eq_left hi,finiteLiftCoordinateVector_apply]
    change (if i₀ = j then 1 else 0) = _
    have hkey : i₀ = j ↔ i = sectionIncl hF j :=
      ⟨fun h => he.symm.trans (congrArg (sectionIncl hF) h),
        fun h => (sectionIncl_injective hF) (he.trans h)⟩
    by_cases h : i₀ = j
    · rw [ite_eq_left h,ite_eq_left (hkey.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun k => h (hkey.mpr k))]
  · have hij : i ≠ sectionIncl hF j := by
      intro hij
      exact hi (hij.symm ▸ j.2.prop)
    simp [hi,hij]

private theorem transfer_toEuclideanLin (F T S : Finset TransverseIndex)
    (hF : F ⊆ S) (hT : T ⊆ S) (A : Matrix (LiftRow × S) (LiftRow × S) ℂ)
    (x : ExteriorSpace T) :
    finiteRowsTransfer S F (A.toEuclideanLin (finiteRowsTransfer T S x)) =
      (A.submatrix (sectionIncl hF) (sectionIncl hT)).toEuclideanLin x := by
  have h : (finiteRowsTransfer S F).toLinearMap.comp
      (A.toEuclideanLin.comp (finiteRowsTransfer T S).toLinearMap) =
      (A.submatrix (sectionIncl hF) (sectionIncl hT)).toEuclideanLin := by
    apply (EuclideanSpace.basisFun (LiftRow × T) ℂ).toBasis.ext
    intro j
    rw [show (EuclideanSpace.basisFun (LiftRow × T) ℂ).toBasis j =
      EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply (LiftRow × T) ℂ j,
      ← finiteLiftCoordinateVector_eq_single]
    apply PiLp.ext
    intro i
    simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
    rw [finiteRowsTransfer_coordinateVector T S hT,finiteRowsTransfer_apply,dite_eq_left (hF i.2.prop)]
    change A.toEuclideanLin (finiteLiftCoordinateVector S (sectionIncl hT j)) (sectionIncl hF i) =
      (A.submatrix (sectionIncl hF) (sectionIncl hT)).toEuclideanLin
        (finiteLiftCoordinateVector T j) i
    simp only [finiteLiftCoordinateVector_eq_single]
    have applySingle {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
        (M : Matrix ι κ ℂ) (a : ι) (b : κ) :
        M.toEuclideanLin (EuclideanSpace.single b 1) a = M a b := by
      change (∑ k, M a k * (EuclideanSpace.single b 1).ofLp k) = _
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hkb
        simp [hkb]
      · simp
    calc
      _ = A (sectionIncl hF i) (sectionIncl hT j) :=
        applySingle (ι := LiftRow × S) (κ := LiftRow × S) A (sectionIncl hF i) (sectionIncl hT j)
      _ = (A.submatrix (sectionIncl hF) (sectionIncl hT)) i j := rfl
      _ = _ := (applySingle (ι := LiftRow × F) (κ := LiftRow × T)
        (A.submatrix (sectionIncl hF) (sectionIncl hT)) i j).symm
  exact congrArg (fun A : ExteriorSpace T →ₗ[ℂ] ExteriorSpace F => A x) h

theorem exteriorOperator_transfer_same (r : MiddleWindowRow) (e : ℝ)
    (F S : Finset TransverseIndex) (hF : F ⊆ S) (x : ExteriorSpace F) :
    finiteRowsTransfer S F (r.exteriorOperator e S (finiteRowsTransfer F S x)) =
      r.exteriorOperator e F x := by
  change finiteRowsTransfer S F ((r.exteriorMatrix e S).toEuclideanLin (finiteRowsTransfer F S x)) =
    (r.exteriorMatrix e F).toEuclideanLin x
  rw [transfer_toEuclideanLin F F S hF hF]
  have h : (r.exteriorMatrix e S).submatrix (sectionIncl hF) (sectionIncl hF) = r.exteriorMatrix e F := by
    ext i j
    simp only [Matrix.submatrix_apply,exteriorMatrix,(sectionIncl_injective hF).eq_iff]
    rfl
  rw [h]

theorem exteriorOperator_transfer_cross (r : MiddleWindowRow) (e : ℝ)
    (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S) (hDisj : Disjoint F T)
    (x : ExteriorSpace T) :
    finiteRowsTransfer S F (r.exteriorOperator e S (finiteRowsTransfer T S x)) =
      annulusExteriorCross F T x := by
  change finiteRowsTransfer S F ((r.exteriorMatrix e S).toEuclideanLin (finiteRowsTransfer T S x)) =
    (annulusExteriorCrossMatrix F T).toEuclideanLin x
  rw [transfer_toEuclideanLin F T S hF hT]
  have h : (r.exteriorMatrix e S).submatrix (sectionIncl hF) (sectionIncl hT) =
      annulusExteriorCrossMatrix F T := by
    ext i j
    have hne : sectionIncl hF i ≠ sectionIncl hT j := by
      intro hij
      have hm : i.2.val = j.2.val := congrArg (fun k : LiftRow × S => k.2.val) hij
      exact Finset.disjoint_left.mp hDisj i.2.prop (hm.symm ▸ j.2.prop)
    simp only [Matrix.submatrix_apply,exteriorMatrix,hne,ite_false,add_zero]
    rfl
  rw [h]

theorem exteriorOperator_partition_blocks (r : MiddleWindowRow) (e : ℝ)
    (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S)
    (hDisj : Disjoint F T) (hCover : F ∪ T = S) (w : ExteriorSpace F × ExteriorSpace T) :
    let P := finiteRowsPartitionEquiv (ι := LiftRow) F T S hF hT hDisj hCover
    let C := annulusExteriorCross F T
    P.symm (r.exteriorOperator e S (P w)) =
      (r.exteriorOperator e F w.1+C w.2,C.adjoint w.1+r.exteriorOperator e T w.2) := by
  intro P C
  have hP : P w = finiteRowsTransfer F S w.1+finiteRowsTransfer T S w.2 := rfl
  have hInv (z : ExteriorSpace S) :
      P.symm z = (finiteRowsTransfer S F z,finiteRowsTransfer S T z) := rfl
  rw [hP,hInv]
  apply Prod.ext
  · simp only [map_add,r.exteriorOperator_transfer_same e F S hF,
      r.exteriorOperator_transfer_cross e F T S hF hT hDisj,C]
  · simp only [map_add,r.exteriorOperator_transfer_same e T S hT,
      r.exteriorOperator_transfer_cross e T F S hT hF hDisj.symm,C,rotatedCrossAdjoint_eq_swap]

theorem exteriorOperator_partition_quadratic (r : MiddleWindowRow) (e : ℝ)
    (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S)
    (hDisj : Disjoint F T) (hCover : F ∪ T = S) (w : ExteriorSpace F × ExteriorSpace T) :
    let P := finiteRowsPartitionEquiv (ι := LiftRow) F T S hF hT hDisj hCover
    let C := annulusExteriorCross F T
    (inner ℂ (P w) (r.exteriorOperator e S (P w))).re =
      (inner ℂ w.1 (r.exteriorOperator e F w.1+C w.2)).re +
      (inner ℂ w.2 (C.adjoint w.1+r.exteriorOperator e T w.2)).re := by
  intro P C
  let y := r.exteriorOperator e S (P w)
  change (inner ℂ (P w) y).re = _
  have hY : P.symm y = (r.exteriorOperator e F w.1+C w.2,C.adjoint w.1+r.exteriorOperator e T w.2) :=
    r.exteriorOperator_partition_blocks e F T S hF hT hDisj hCover w
  have hInner := finiteRowsPartitionEquiv_inner F T S hF hT hDisj hCover w (P.symm y)
  change inner ℂ (P w) (P (P.symm y)) = _ at hInner
  rw [LinearEquiv.apply_symm_apply,hY] at hInner
  rw [hInner,Complex.add_re]

end PeriodicAcoustic.Class65.MiddleWindowRow
