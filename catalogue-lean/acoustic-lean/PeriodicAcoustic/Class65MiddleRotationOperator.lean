import PeriodicAcoustic.Class65MiddleFiniteRotation
import PeriodicAcoustic.Class65MiddleHadamardIsometry
import PeriodicAcoustic.Class65MiddleExteriorHilbert

/-! The copy congruence identifies the physical finite lift as a Euclidean
operator, preserving the quadratic pairing and its positive margins. -/

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

def liftCopyCoordinates (T : Finset TransverseIndex) :
    CopyOrderSpace (Fin 4 × T) ≃ₗᵢ[ℂ] ExteriorSpace T :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (rotationIndexEquiv T)

theorem liftCopyCoordinates_apply (T : Finset TransverseIndex) (x : CopyOrderSpace (Fin 4 × T))
    (i : RotationIndex T) : liftCopyCoordinates T x (rotationIndexEquiv T i) = x i := by
  change x ((rotationIndexEquiv T).symm (rotationIndexEquiv T i)) = x i
  rw [Equiv.symm_apply_apply]

private theorem liftCopyCoordinates_single (T : Finset TransverseIndex) (j : RotationIndex T) :
    liftCopyCoordinates T (EuclideanSpace.single j 1) =
      finiteLiftCoordinateVector T (rotationIndexEquiv T j) := by
  apply PiLp.ext
  intro k
  obtain ⟨i,rfl⟩ := (rotationIndexEquiv T).surjective k
  rw [liftCopyCoordinates_apply,finiteLiftCoordinateVector_apply]
  simp [eq_comm]

private theorem euclideanLin_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) :
    A.toEuclideanLin (EuclideanSpace.single j 1) i = A i j := by
  change (∑ k, A i k * ((EuclideanSpace.single j 1).ofLp k)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [h]
  · simp

private def operatorCopyMatrix (T : Finset TransverseIndex) (B : ExteriorSpace T →L[ℂ] ExteriorSpace T) :
    Matrix (RotationIndex T) (RotationIndex T) ℂ :=
  fun i j => B (finiteLiftCoordinateVector T (rotationIndexEquiv T j)) (rotationIndexEquiv T i)

set_option maxRecDepth 4096 in
private theorem liftCopyCoordinates_operatorCopyMatrix (T : Finset TransverseIndex)
    (B : ExteriorSpace T →L[ℂ] ExteriorSpace T) (x : CopyOrderSpace (Fin 4 × T)) :
    liftCopyCoordinates T ((operatorCopyMatrix T B).toEuclideanLin x) =
      B (liftCopyCoordinates T x) := by
  have h : (liftCopyCoordinates T).toLinearMap.comp (operatorCopyMatrix T B).toEuclideanLin =
      B.toLinearMap.comp (liftCopyCoordinates T).toLinearMap := by
    apply (EuclideanSpace.basisFun (RotationIndex T) ℂ).toBasis.ext
    intro j
    rw [show (EuclideanSpace.basisFun (RotationIndex T) ℂ).toBasis j =
      EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply (RotationIndex T) ℂ j]
    change liftCopyCoordinates T ((operatorCopyMatrix T B).toEuclideanLin (EuclideanSpace.single j 1)) =
      B (liftCopyCoordinates T (EuclideanSpace.single j 1))
    apply PiLp.ext
    intro k
    obtain ⟨i,rfl⟩ := (rotationIndexEquiv T).surjective k
    rw [liftCopyCoordinates_apply,euclideanLin_apply_single,liftCopyCoordinates_single]
    rfl
  exact congrArg (fun A : CopyOrderSpace (Fin 4 × T) →ₗ[ℂ] ExteriorSpace T => A x) h

theorem liftCopyCoordinates_liftMatrix (r : MiddleWindowRow) (e : ℝ)
    (T : Finset TransverseIndex) (x : CopyOrderSpace (Fin 4 × T)) :
    liftCopyCoordinates T ((r.liftMatrixInCopyOrder e T).toEuclideanLin x) =
      finiteLiftOperator T r.liftPhaseRow e (liftCopyCoordinates T x) :=
  liftCopyCoordinates_operatorCopyMatrix T (finiteLiftOperator T r.liftPhaseRow e) x

theorem liftCopyCoordinates_rotatedMatrix (r : MiddleWindowRow) (e : ℝ)
    (T : Finset TransverseIndex) (x : CopyOrderSpace (Fin 4 × T)) :
    liftCopyCoordinates T ((middleHadamard*r.liftMatrixInCopyOrder e T*middleHadamard).toEuclideanLin x) =
      r.exteriorOperator e T (liftCopyCoordinates T x) := by
  apply PiLp.ext
  intro k
  obtain ⟨i,rfl⟩ := (rotationIndexEquiv T).surjective k
  rw [liftCopyCoordinates_apply]
  change (∑ j, ((middleHadamard (α := Fin 4 × T)*r.liftMatrixInCopyOrder e T*
    middleHadamard (α := Fin 4 × T)) : Matrix (RotationIndex T) (RotationIndex T) ℂ) i j*x j) =
    ∑ j : LiftRow × T, r.exteriorMatrix e T (rotationIndexEquiv T i) j*(liftCopyCoordinates T x) j
  simp_rw [r.liftMatrixInCopyOrder_hadamard_apply]
  conv_rhs => rw [← Equiv.sum_comp (rotationIndexEquiv T)]
  simp only [liftCopyCoordinates_apply]

def rotatedToLiteralLift (T : Finset TransverseIndex) : ExteriorSpace T ≃ₗᵢ[ℂ] ExteriorSpace T :=
  ((liftCopyCoordinates T).symm.trans (hadamardIsometry (Fin 4 × T))).trans (liftCopyCoordinates T)

private theorem hadamardOperator_rotate_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Bool × ι) (Bool × ι) ℂ) (x : CopyOrderSpace ι) :
    hadamardOperator ι ((middleHadamard*A*middleHadamard).toEuclideanLin x) =
      A.toEuclideanLin (hadamardOperator ι x) := by
  apply PiLp.ext
  intro i
  change (middleHadamard *ᵥ ((middleHadamard*A*middleHadamard) *ᵥ x.ofLp)) i =
    (A *ᵥ (middleHadamard *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc (middleHadamard : Matrix (Bool × ι) (Bool × ι) ℂ),
    ← Matrix.mul_assoc,middleHadamard_square,Matrix.one_mul,Matrix.mulVec_mulVec]

private theorem rotatedToLiteralLift_conjugacy (T : Finset TransverseIndex)
    (A : Matrix (RotationIndex T) (RotationIndex T) ℂ)
    (B D : ExteriorSpace T →L[ℂ] ExteriorSpace T)
    (hB : ∀ x, liftCopyCoordinates T (A.toEuclideanLin x) = B (liftCopyCoordinates T x))
    (hD : ∀ x, liftCopyCoordinates T ((middleHadamard*A*middleHadamard).toEuclideanLin x) =
      D (liftCopyCoordinates T x))
    (u : ExteriorSpace T) :
    rotatedToLiteralLift T (D u) = B (rotatedToLiteralLift T u) := by
  obtain ⟨x,rfl⟩ := (liftCopyCoordinates T).surjective u
  rw [← hD x]
  simp only [rotatedToLiteralLift,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply,hadamardIsometry_apply]
  rw [hadamardOperator_rotate_action,hB]

theorem rotatedToLiteralLift_operator (r : MiddleWindowRow) (e : ℝ)
    (T : Finset TransverseIndex) (u : ExteriorSpace T) :
    rotatedToLiteralLift T (r.exteriorOperator e T u) =
      finiteLiftOperator T r.liftPhaseRow e (rotatedToLiteralLift T u) :=
  rotatedToLiteralLift_conjugacy T (r.liftMatrixInCopyOrder e T)
    (finiteLiftOperator T r.liftPhaseRow e) (r.exteriorOperator e T)
    (r.liftCopyCoordinates_liftMatrix e T) (r.liftCopyCoordinates_rotatedMatrix e T) u

theorem rotatedToLiteralLift_inner (r : MiddleWindowRow) (e : ℝ)
    (T : Finset TransverseIndex) (u : ExteriorSpace T) :
    inner ℂ u (r.exteriorOperator e T u) =
      inner ℂ (rotatedToLiteralLift T u)
        (finiteLiftOperator T r.liftPhaseRow e (rotatedToLiteralLift T u)) := by
  rw [← r.rotatedToLiteralLift_operator,LinearIsometryEquiv.inner_map_map]

end PeriodicAcoustic.Class65.MiddleWindowRow
