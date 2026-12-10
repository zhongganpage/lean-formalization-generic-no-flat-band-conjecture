import PeriodicAcoustic.Class59RetainedStencilData
import PeriodicAcoustic.Class59LineCompression
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Literal directional Fourier blocks of the actual retained signed matrix. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class59

def retainedComplexCoefficient (q : TransverseMode) : Matrix RetainedRow RetainedRow ℂ :=
  GaussianRat.complexMatrix (fun i j => retainedSignedCoefficient q i j)

@[simp] theorem retainedComplexCoefficient_apply (q : TransverseMode) (i j : RetainedRow) :
    retainedComplexCoefficient q i j = GaussianRat.toComplex (retainedSignedCoefficient q i j) := rfl

set_option maxHeartbeats 1000000 in
theorem retainedSignedCoefficient_neg (k : Fin 5) (i j : RetainedRow) :
    retainedSignedCoefficient (-resonantShift k) i j =
      star (retainedSignedCoefficient (resonantShift k) j i) := by
  have h : ∀ (k : Fin 5) (i j : RetainedRow),
      retainedSignedCoefficient (-resonantShift k) i j =
        star (retainedSignedCoefficient (resonantShift k) j i) := by
    decide +kernel
  exact h k i j

theorem retainedComplexCoefficient_neg (k : Fin 5) :
    retainedComplexCoefficient (-resonantShift k) = (retainedComplexCoefficient (resonantShift k))ᴴ := by
  ext i j
  change GaussianRat.toComplex (retainedSignedCoefficient (-resonantShift k) i j) =
    conj (GaussianRat.toComplex (retainedSignedCoefficient (resonantShift k) j i))
  rw [retainedSignedCoefficient_neg,GaussianRat.toComplex_star]

def retainedConstantBlock : EuclideanSpace ℂ RetainedRow →L[ℂ] EuclideanSpace ℂ RetainedRow :=
  Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) (retainedComplexCoefficient 0)

def retainedDirectionalBlock (k : Fin 5) :
    EuclideanSpace ℂ RetainedRow →L[ℂ] EuclideanSpace ℂ RetainedRow :=
  Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) (retainedComplexCoefficient (resonantShift k))

theorem retainedDirectionalBlock_adjoint (k : Fin 5) :
    (retainedDirectionalBlock k).adjoint =
      Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) (retainedComplexCoefficient (-resonantShift k)) := by
  change star (Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ)
    (retainedComplexCoefficient (resonantShift k))) = _
  rw [← map_star,retainedComplexCoefficient_neg]
  rfl

theorem retainedSignedMatrix_eq_directional (y : Class43.TransverseCell) (i j : RetainedRow) :
    retainedSignedMatrix y i j = retainedComplexCoefficient 0 i j +
      ∑ k, (retainedComplexCoefficient (resonantShift k) i j*mFourier (resonantShift k) y +
        retainedComplexCoefficient (-resonantShift k) i j*mFourier (-resonantShift k) y) := by
  classical
  have hPos : Function.Injective resonantShift := by
    have h : ∀ i j : Fin 5, resonantShift i = resonantShift j → i = j := by decide +kernel
    exact fun _ _ hEq => h _ _ hEq
  have hNeg : Function.Injective (fun k => -resonantShift k) := fun _ _ h => hPos (neg_injective h)
  have hZero : (0 : TransverseMode) ∉
      ((Finset.univ.image resonantShift) ∪ (Finset.univ.image fun i => -resonantShift i)) := by
    decide +kernel
  have hDisjoint : Disjoint (Finset.univ.image resonantShift)
      (Finset.univ.image fun i => -resonantShift i) := by
    decide +kernel
  rw [retainedSignedMatrix_eq_fourier,retainedTransverseSupport,Finset.sum_insert hZero,
    Finset.sum_union hDisjoint,Finset.sum_image (fun _ _ _ _ h => hPos h),
    Finset.sum_image (fun _ _ _ _ h => hNeg h),← Finset.sum_add_distrib,mFourier_zero]
  simp only [retainedComplexCoefficient_apply,ContinuousMap.one_apply,mul_one]

def retainedFourierOperator :
    TransverseBlockL2 (EuclideanSpace ℂ RetainedRow) →L[ℂ]
      TransverseBlockL2 (EuclideanSpace ℂ RetainedRow) :=
  transverseMaterialOperator retainedConstantBlock retainedDirectionalBlock

def retainedLineFourierOperator (k : Fin 5) :
    TransverseBlockL2 (EuclideanSpace ℂ RetainedRow) →L[ℂ]
      TransverseBlockL2 (EuclideanSpace ℂ RetainedRow) :=
  transverseLineOperator k retainedConstantBlock retainedDirectionalBlock

theorem euclideanBlock_apply (A : Matrix RetainedRow RetainedRow ℂ)
    (v : EuclideanSpace ℂ RetainedRow) (i : RetainedRow) :
    Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) A v i = ∑ j, A i j*v j := rfl

/-- Exact retained material action on the transverse Fourier coefficients
of the actual physical axial block. -/
theorem retainedFourierOperator_physical_apply (f : CellL2) (m : TransverseMode) (i : RetainedRow) :
    retainedFourierOperator (retainedPhysicalFourier f) m i =
      (∑ j, retainedComplexCoefficient 0 i j * mFourierCoeff f (Fin.cons (retainedLabel j) m)) +
      ∑ k, ((∑ j, retainedComplexCoefficient (resonantShift k) i j *
          mFourierCoeff f (Fin.cons (retainedLabel j) (m-resonantShift k))) +
        (∑ j, retainedComplexCoefficient (-resonantShift k) i j *
          mFourierCoeff f (Fin.cons (retainedLabel j) (m+resonantShift k)))) := by
  unfold retainedFourierOperator
  rw [transverseMaterialOperator_apply]
  simp only [retainedDirectionalBlock_adjoint]
  simp only [retainedDirectionalBlock,retainedConstantBlock,
    PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply,euclideanBlock_apply,retainedPhysicalFourier,
    physicalAxialBlockFourier_apply,retainedLabel]

end PeriodicAcoustic.Class59
