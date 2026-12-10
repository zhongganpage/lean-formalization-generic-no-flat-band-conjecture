import PeriodicAcoustic.Class63FiniteBoundaryGram
import PeriodicAcoustic.Class63FiniteLiftEnergyPerturbation

/-! The actual finite midpoint lift and full boundary Gram are exactly
the two Gaussian-rational matrices verified by the source replay. -/

noncomputable section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

private theorem toEuclideanLin_liftCoordinateVector (S : Finset TransverseIndex)
    (A : Matrix (LiftRow × {m // m ∈ S}) (LiftRow × {m // m ∈ S}) ℂ)
    (a b : LiftRow × {m // m ∈ S}) :
    A.toEuclideanLin (finiteLiftCoordinateVector S b) a = A a b := by
  classical
  change (∑ k, A a k*finiteLiftCoordinateVector S b k) = _
  rw [Finset.sum_eq_single b]
  · simp [finiteLiftCoordinateVector_apply]
  · intro k _ hk
    simp [finiteLiftCoordinateVector_apply,hk]
  · simp

def literalLiftComparisonOperator (r : WindowRow) (upper : Bool) :
    FiniteLiftRows (transverseDisk r) →L[ℂ] FiniteLiftRows (transverseDisk r) :=
  (finiteComparisonMatrix r upper).toEuclideanLin.toContinuousLinearMap

set_option maxRecDepth 2400 in
set_option maxHeartbeats 850000 in
private theorem finiteLiftBoundaryGram_apply_coordinate (D : Finset TransverseIndex)
    (a b : LiftRow × {m // m ∈ D}) :
    let C := finiteLiftBoundary D (boundaryTransverseLabels D)
    (C.comp C.adjoint) (finiteLiftCoordinateVector D b) a =
      (boundaryGramEntry D (a.1,a.2.val) (b.1,b.2.val)).toComplex := by
  intro C
  have h := congrArg (fun T : FiniteLiftRows D →ₗ[ℂ] FiniteLiftRows D =>
    T (finiteLiftCoordinateVector D b) a) (finiteLiftBoundaryGram_toLinearMap_eq D)
  exact h.trans ((toEuclideanLin_liftCoordinateVector D
    (finiteLiftBoundaryMatrix D (boundaryTransverseLabels D) *
      (finiteLiftBoundaryMatrix D (boundaryTransverseLabels D))ᴴ) a b).trans
    (finiteLiftBoundaryMatrix_mul_conjTranspose D a b))

private theorem literalLowerComparisonMatrix_apply (r : WindowRow) (a b : FiniteLiftIndex r) :
    finiteComparisonMatrix r false a b =
      (liftedFourierEntry r r.midpoint (a.1,a.2.val) (b.1,b.2.val)).toComplex -
        ((r.radius : ℝ) : ℂ)*(if a = b then 1 else 0) -
        ((r.exteriorInverseBound : ℝ) : ℂ)*
          (boundaryGramEntry (transverseDisk r) (a.1,a.2.val) (b.1,b.2.val)).toComplex := by
  change (finiteComparisonEntry r false a b).toComplex = _
  simp only [finiteComparisonEntry,Bool.false_eq_true,ite_false,map_add,map_mul,
    GaussianRat.toComplex_real]
  by_cases h : a = b
  · rw [ite_eq_left h,ite_eq_left h,GaussianRat.toComplex_real]
    push_cast
    ring
  · rw [ite_eq_right h,ite_eq_right h,map_zero]
    push_cast
    ring

private def literalLiftLowerModel (r : WindowRow) :
    FiniteLiftRows (transverseDisk r) →L[ℂ] FiniteLiftRows (transverseDisk r) :=
    let D := transverseDisk r
    let C := finiteLiftBoundary D (boundaryTransverseLabels D)
    finiteLiftOperator D r (r.midpoint : ℝ) -
      (r.radius : ℝ) • (1 : FiniteLiftRows D →L[ℂ] FiniteLiftRows D) -
      (r.exteriorInverseBound : ℝ) • (C.comp C.adjoint)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 600000 in
private theorem literalLowerComparison_apply_coordinate (r : WindowRow) (b : FiniteLiftIndex r) :
    literalLiftComparisonOperator r false (finiteLiftCoordinateVector (transverseDisk r) b) =
      literalLiftLowerModel r (finiteLiftCoordinateVector (transverseDisk r) b) := by
  unfold literalLiftLowerModel
  let D := transverseDisk r
  let u := finiteLiftCoordinateVector D b
  apply PiLp.ext
  intro a
  have hLo : literalLiftComparisonOperator r false u a = finiteComparisonMatrix r false a b :=
    toEuclideanLin_liftCoordinateVector D (finiteComparisonMatrix r false) a b
  rw [hLo,literalLowerComparisonMatrix_apply]
  simp only [sub_apply,PiLp.sub_apply,smul_apply,PiLp.smul_apply,Complex.real_smul,
    one_apply_eq_self,finiteLiftCoordinateVector_apply]
  rw [finiteLiftOperator_basis_entry,finiteLiftBoundaryGram_apply_coordinate]

set_option maxRecDepth 2400 in
private theorem finiteLiftMaps_ext_on_coordinates (D : Finset TransverseIndex)
    (A B : FiniteLiftRows D →L[ℂ] FiniteLiftRows D)
    (h : ∀ b : LiftRow × {m // m ∈ D},
      A (finiteLiftCoordinateVector D b) = B (finiteLiftCoordinateVector D b)) :
    A = B := by
  classical
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (LiftRow × {m // m ∈ D}) ℂ).toBasis.ext
  intro b
  change A (EuclideanSpace.basisFun (LiftRow × {m // m ∈ D}) ℂ b) =
    B (EuclideanSpace.basisFun (LiftRow × {m // m ∈ D}) ℂ b)
  rw [EuclideanSpace.basisFun_apply,← finiteLiftCoordinateVector_eq_single D]
  exact h b


set_option maxRecDepth 2400 in
private theorem literalLiftComparisonOperator_eq_lowerModel (r : WindowRow) :
    literalLiftComparisonOperator r false = literalLiftLowerModel r :=
  finiteLiftMaps_ext_on_coordinates (transverseDisk r)
    (literalLiftComparisonOperator r false) (literalLiftLowerModel r)
    (literalLowerComparison_apply_coordinate r)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
theorem literalLiftComparisonOperator_lower_eq (r : WindowRow) :
    let D := transverseDisk r
    let C := finiteLiftBoundary D (boundaryTransverseLabels D)
    literalLiftComparisonOperator r false =
      finiteLiftOperator D r (r.midpoint : ℝ) -
        (r.radius : ℝ) • (1 : FiniteLiftRows D →L[ℂ] FiniteLiftRows D) -
        (r.exteriorInverseBound : ℝ) • (C.comp C.adjoint) := by
  change literalLiftComparisonOperator r false = literalLiftLowerModel r
  exact literalLiftComparisonOperator_eq_lowerModel r


set_option maxRecDepth 2400 in
set_option maxHeartbeats 600000 in
theorem literalLiftComparisonOperator_diagonal_pairing (r : WindowRow) (upper : Bool)
    (a : FiniteLiftIndex r) :
    inner ℂ (finiteLiftCoordinateVector (transverseDisk r) a)
      (literalLiftComparisonOperator r upper (finiteLiftCoordinateVector (transverseDisk r) a)) =
        finiteComparisonMatrix r upper a a := by
  rw [finiteLiftCoordinateVector_eq_single,EuclideanSpace.inner_single_left]
  simp only [map_one,one_mul]
  rw [← finiteLiftCoordinateVector_eq_single]
  exact toEuclideanLin_liftCoordinateVector _ _ _ _

end PeriodicAcoustic.Class63
