import PeriodicAcoustic.Class63FiniteLiftEntriesExact
import PeriodicAcoustic.Class63FiniteLiftTransfers

/-! The literal disk-to-boundary Gaussian-rational block produces
the exact Gram matrix in the source comparison. -/

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

def finiteLiftBoundaryMatrix (D B : Finset TransverseIndex) :
    Matrix (LiftRow × {m // m ∈ D}) (LiftRow × {m // m ∈ B}) ℂ :=
  fun a b => (liftedPotentialCoefficient (a.2.val-b.2.val) a.1 b.1).toComplex

abbrev finiteLiftBoundary (D B : Finset TransverseIndex) : FiniteLiftRows B →L[ℂ] FiniteLiftRows D :=
  finiteLiftCrossPotential D B

theorem finiteLiftCoordinateVector_eq_single (S : Finset TransverseIndex)
    (j : LiftRow × {m // m ∈ S}) :
    finiteLiftCoordinateVector S j = EuclideanSpace.single j 1 := by
  apply PiLp.ext
  intro k
  simp [finiteLiftCoordinateVector_apply]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 600000 in
theorem finiteLiftBoundary_toLinearMap_eq (D B : Finset TransverseIndex) :
    (finiteLiftBoundary D B).toLinearMap = (finiteLiftBoundaryMatrix D B).toEuclideanLin := by
  classical
  apply (EuclideanSpace.basisFun (LiftRow × {m // m ∈ B}) ℂ).toBasis.ext
  intro j
  change finiteLiftBoundary D B (EuclideanSpace.basisFun _ ℂ j) =
    (finiteLiftBoundaryMatrix D B).toEuclideanLin (EuclideanSpace.basisFun _ ℂ j)
  rw [EuclideanSpace.basisFun_apply,← finiteLiftCoordinateVector_eq_single]
  apply PiLp.ext
  intro k
  change finiteRowsSection D (liftPotentialOperator (finiteRowsInsert B (finiteLiftCoordinateVector B j))) k =
    ∑ b, finiteLiftBoundaryMatrix D B k b * finiteLiftCoordinateVector B j b
  rw [finiteRowsSection_eq_restrict,finiteRowsInsert_liftCoordinateVector]
  change liftPotentialOperator (liftFourierBasisVector j.1 j.2.val) k.1 k.2.val = _
  rw [liftPotentialOperator_matrixEntry,Finset.sum_eq_single j]
  · simp [finiteLiftBoundaryMatrix,finiteLiftCoordinateVector_apply]
  · intro b _ hb
    simp [finiteLiftCoordinateVector_apply,hb]
  · simp

theorem finiteLiftBoundaryMatrix_mul_conjTranspose (D : Finset TransverseIndex)
    (a b : LiftRow × {m // m ∈ D}) :
    (finiteLiftBoundaryMatrix D (boundaryTransverseLabels D) *
      (finiteLiftBoundaryMatrix D (boundaryTransverseLabels D))ᴴ) a b =
      (boundaryGramEntry D (a.1,a.2.val) (b.1,b.2.val)).toComplex := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type,boundaryGramEntry,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_sum]
  let B := boundaryTransverseLabels D
  let u (n : TransverseIndex) := liftedPotentialCoefficient (a.2.val-n) a.1 t
  let v (n : TransverseIndex) := liftedPotentialCoefficient (b.2.val-n) b.1 t
  change (∑ n : {m // m ∈ B}, (u n.val).toComplex * star (v n.val).toComplex) =
    ∑ n ∈ B, (u n*star (v n)).toComplex
  rw [← Finset.sum_attach B (fun n => (u n*star (v n)).toComplex)]
  have hAttach : (Finset.univ : Finset {m // m ∈ B}) = B.attach := by
    ext j
    simp
  rw [hAttach]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul,GaussianRat.toComplex_star]
  rfl

set_option maxRecDepth 2400 in
set_option maxHeartbeats 600000 in
theorem finiteLiftBoundaryGram_toLinearMap_eq (D : Finset TransverseIndex) :
    let C := finiteLiftBoundary D (boundaryTransverseLabels D)
    (C.comp C.adjoint).toLinearMap =
      (finiteLiftBoundaryMatrix D (boundaryTransverseLabels D) *
        (finiteLiftBoundaryMatrix D (boundaryTransverseLabels D))ᴴ).toEuclideanLin := by
  intro C
  have hC : C.toLinearMap = (finiteLiftBoundaryMatrix D (boundaryTransverseLabels D)).toEuclideanLin :=
    finiteLiftBoundary_toLinearMap_eq _ _
  apply LinearMap.ext
  intro x
  change C.toLinearMap (C.adjoint.toLinearMap x) = _
  rw [hC,← ContinuousLinearMap.adjoint_toLinearMap,hC,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change WithLp.toLp 2 (_ *ᵥ (WithLp.toLp 2 (_ *ᵥ x.ofLp)).ofLp) = WithLp.toLp 2 (_ *ᵥ x.ofLp)
  rw [WithLp.ofLp_toLp,Matrix.mulVec_mulVec]

end PeriodicAcoustic.Class63
