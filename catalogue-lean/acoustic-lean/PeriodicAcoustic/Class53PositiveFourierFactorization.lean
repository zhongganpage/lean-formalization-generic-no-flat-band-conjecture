import PeriodicAcoustic.Class53PositiveStencilApproximation
import PeriodicAcoustic.Class53ResidualFourierPairs
import PeriodicAcoustic.Class53ResidualSquareAssembly

/-! Finish the finite positive Fourier-square factorization using the
canonical conjugate pairs of the actual small Gram residual. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

/-- A small finite Hermitian residual is absorbed into the constant
coercivity budget by one square for each nonzero conjugate pair. -/
theorem exists_residual_completedSquares_of_small_wiener (a : ℝ) (B L : MatrixStencil)
    (hL : ∀ x, (matrixStencilValue L x).IsHermitian)
    (hSmall : matrixWienerMass (matrixStencilValue L) < a/2) :
    ∃ D : WeightedMatrixSquares (Option (orientedResidualFrequencies L)),
      (D.constant-a • (1 : MaterialMatrix)).PosDef ∧ ∀ x,
        D.field x = (2*a) • (1 : MaterialMatrix)+
          (matrixStencilValue B x)ᴴ*matrixStencilValue B x+matrixStencilValue L x := by
  classical
  let S := orientedResidualFrequencies L
  let R : S → MaterialMatrix := fun r => matrixFourierCoefficient (matrixStencilValue L) r
  let R0 : MaterialMatrix := matrixFourierCoefficient (matrixStencilValue L) 0
  have hNz (r : S) : R r ≠ 0 := orientedResidualFrequency_coeff_ne_zero L r.property
  let q : S → ℚ := fun r => Classical.choose (exists_rational_residual_scale (hNz r))
  let t : S → ℝ := fun r => q r
  have ht (r : S) : ‖R r‖ < t r ∧ t r < 2*‖R r‖ :=
    Classical.choose_spec (exists_rational_residual_scale (hNz r))
  have hPos (r : S) : 0 < t r := (norm_nonneg _).trans_lt (ht r).1
  have hBudget : ‖R0‖+∑ r : S, 2*t r < a := by
    have hCost : (∑ r : S, 2*t r) ≤ ∑ r : S, 4*‖R r‖ := by
      exact Finset.sum_le_sum (fun r _ => by linarith only [(ht r).2])
    have hNorm : (∑ r : S, ‖R r‖) =
        ∑ r ∈ S, ‖matrixFourierCoefficient (matrixStencilValue L) r‖ :=
      Finset.sum_coe_sort S (fun r => ‖matrixFourierCoefficient (matrixStencilValue L) r‖)
    have hFourSum : (∑ r : S, 4*‖R r‖) =
        4 * ∑ r ∈ S, ‖matrixFourierCoefficient (matrixStencilValue L) r‖ :=
      (Finset.mul_sum Finset.univ (fun r : S => ‖R r‖) 4).symm.trans
        (congrArg (fun n : ℝ => 4*n) hNorm)
    rw [hFourSum] at hCost
    have hOne := matrixWienerMass_eq_residual_pair_budget L hL
    change matrixWienerMass (matrixStencilValue L) =
      ‖R0‖+2*(∑ r ∈ S, ‖matrixFourierCoefficient (matrixStencilValue L) r‖) at hOne
    linarith only [hSmall, hCost, hOne, norm_nonneg R0]
  let D := residualCompletedSquares a B R0 (fun r : S => (r : Index)) R t hPos
  refine ⟨D, ?_, fun x => ?_⟩
  · exact residualCompletedSquares_constant_remainder_posDef_of_twice_budget _ _ _ _ _ _
      (matrixFourierCoefficient_zero_isHermitian L hL) hPos (fun r => (ht r).1.le) hBudget
  · have hD := residualCompletedSquares_field a B R0 (fun r : S => (r : Index)) R t hPos x
    have hPairs := matrixStencilValue_eq_residual_pairs L hL x
    change D.field x = _
    rw [hD, hPairs]
    change _ + _ + R0 +
      (∑ r : S, (mFourier (r : Index) x • matrixFourierCoefficient (matrixStencilValue L) r+
        conj (mFourier (r : Index) x) • (matrixFourierCoefficient (matrixStencilValue L) r)ᴴ)) =
      _ + _ + (R0+∑ r ∈ S,
        (mFourier r x • matrixFourierCoefficient (matrixStencilValue L) r+
          conj (mFourier r x) • (matrixFourierCoefficient (matrixStencilValue L) r)ᴴ))
    let pairTerm (r : Index) : MaterialMatrix :=
      mFourier r x • matrixFourierCoefficient (matrixStencilValue L) r+
        conj (mFourier r x) • (matrixFourierCoefficient (matrixStencilValue L) r)ᴴ
    change _ + _ + R0 + (∑ r : S, pairTerm r) =
      _ + _ + (R0+∑ r ∈ S, pairTerm r)
    rw [Finset.sum_coe_sort S pairTerm, add_assoc]

private def matrixStencilNeg (L : MatrixStencil) : MatrixStencil :=
  L.map fun p => (p.1,-p.2)

private theorem matrixStencilNeg_value (L : MatrixStencil) (x : Cell) :
    matrixStencilValue (matrixStencilNeg L) x = -matrixStencilValue L x := by
  induction L with
  | nil => simp [matrixStencilNeg, matrixStencilValue_nil]
  | cons p L ih =>
    change matrixStencilValue ((p.1,-p.2)::matrixStencilNeg L) x = _
    rw [matrixStencilValue_cons, matrixStencilValue_cons, ih, neg_add, smul_neg]

private theorem matrixWienerMass_neg (F : Cell → MaterialMatrix) :
    matrixWienerMass (fun x => -F x) = matrixWienerMass F := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using matrixWienerMass_smul (-1) F

/-- A finite Hermitian Fourier matrix with positive uniform spectral
bounds has an exact positive Fourier-square representation after adding
the desired scalar baseline. The constant factor strictly exceeds aI. -/
theorem exists_positiveFourierSquare_factorization (L : MatrixStencil) {a d b : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hdb : d ≤ b)
    (hHerm : ∀ x, (matrixStencilValue L x).IsHermitian)
    (hLow : ∀ x i, d ≤ (hHerm x).eigenvalues i)
    (hHigh : ∀ x i, (hHerm x).eigenvalues i ≤ b) :
    ∃ (S : Finset Index) (D : WeightedMatrixSquares (Option S)),
      (D.constant-a • (1 : MaterialMatrix)).PosDef ∧ ∀ x,
        D.field x = (2*a) • (1 : MaterialMatrix)+matrixStencilValue L x := by
  obtain ⟨B,hB⟩ := exists_matrixStencil_Gram_approximation_of_spectral_bounds L hd hdb
    (show 0 < a/2 by positivity) hHerm hLow hHigh
  let R := L++matrixStencilNeg (matrixStencilProduct (matrixStencilAdjoint B) B)
  have hR (x : Cell) :
      matrixStencilValue R x =
        matrixStencilValue L x-(matrixStencilValue B x)ᴴ*matrixStencilValue B x := by
    rw [show R = _ from rfl, matrixStencilValue_append, matrixStencilNeg_value,
      matrixStencilProduct_value, matrixStencilAdjoint_value, sub_eq_add_neg]
  have hRH (x : Cell) : (matrixStencilValue R x).IsHermitian := by
    rw [hR]
    exact (hHerm x).sub (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  have hSmall : matrixWienerMass (matrixStencilValue R) < a/2 := by
    have h : matrixStencilValue R = fun x =>
        -((matrixStencilValue B x)ᴴ*matrixStencilValue B x-matrixStencilValue L x) :=
      funext (fun x => by rw [hR, neg_sub])
    rw [h, matrixWienerMass_neg]
    exact hB
  obtain ⟨D,hP,hD⟩ := exists_residual_completedSquares_of_small_wiener a B R hRH hSmall
  refine ⟨orientedResidualFrequencies R,D,hP,fun x => ?_⟩
  rw [hD, hR]
  abel

end PeriodicAcoustic.Class53
