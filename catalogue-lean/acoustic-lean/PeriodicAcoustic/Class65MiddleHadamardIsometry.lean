import PeriodicAcoustic.Class65MiddleHadamard
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The matrix copy rotation acts isometrically on Euclidean coordinates. -/

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev CopyOrderSpace (ι : Type*) [Fintype ι] := EuclideanSpace ℂ (Bool × ι)

def hadamardOperator (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CopyOrderSpace ι →L[ℂ] CopyOrderSpace ι :=
  (middleHadamard (α := ι)).toEuclideanLin.toContinuousLinearMap

theorem hadamardOperator_apply (x : CopyOrderSpace ι) (i : Bool × ι) :
    hadamardOperator ι x i = ((middleHadamard (α := ι)) *ᵥ x.ofLp) i :=
  rfl

theorem hadamardOperator_apply_apply (x : CopyOrderSpace ι) :
    hadamardOperator ι (hadamardOperator ι x) = x := by
  apply PiLp.ext
  intro i
  rw [hadamardOperator_apply]
  change (middleHadamard *ᵥ (middleHadamard *ᵥ x.ofLp)) i = x i
  rw [Matrix.mulVec_mulVec,middleHadamard_square,Matrix.one_mulVec]

theorem hadamardOperator_adjoint :
    (hadamardOperator ι).adjoint = hadamardOperator ι := by
  have hLin : (hadamardOperator ι).toLinearMap = (middleHadamard (α := ι)).toEuclideanLin := rfl
  have hAdj : (hadamardOperator ι).adjoint.toLinearMap =
      ((middleHadamard (α := ι))ᴴ).toEuclideanLin := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,← hLin,ContinuousLinearMap.adjoint_toLinearMap]
  apply ContinuousLinearMap.ext
  intro x
  change (hadamardOperator ι).adjoint.toLinearMap x = (hadamardOperator ι).toLinearMap x
  rw [hAdj,middleHadamard_isHermitian.eq,hLin]

def hadamardIsometry (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CopyOrderSpace ι ≃ₗᵢ[ℂ] CopyOrderSpace ι where
  toLinearEquiv := { (hadamardOperator ι).toLinearMap with
    invFun := hadamardOperator ι
    left_inv := hadamardOperator_apply_apply
    right_inv := hadamardOperator_apply_apply }
  norm_map' x := by
    change ‖hadamardOperator ι x‖ = ‖x‖
    have h : inner ℂ (hadamardOperator ι x) (hadamardOperator ι x) = inner ℂ x x := by
      rw [← ContinuousLinearMap.adjoint_inner_right,hadamardOperator_adjoint,
        hadamardOperator_apply_apply]
    have hSq := congrArg Complex.re h
    have hNorm (v : CopyOrderSpace ι) : ‖v‖^2 = (inner ℂ v v).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) v
    rw [← hNorm (hadamardOperator ι x),← hNorm x] at hSq
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using congrArg Real.sqrt hSq

theorem hadamardIsometry_apply (x : CopyOrderSpace ι) :
    hadamardIsometry ι x = hadamardOperator ι x :=
  rfl

end PeriodicAcoustic.Class65
